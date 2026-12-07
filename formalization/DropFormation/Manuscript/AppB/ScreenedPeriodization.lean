import DropFormation.Manuscript.AppB.ScreenedWeight
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Periodizing the screening weight

A positive periodic radius has positive lower and finite upper bounds.
The upper bound gives geometric decay of the weight along its period
translates. The weight derivative has the same summability off the orbit
of the centre.
-/

namespace DropFormation.Manuscript.AppB.ScreenedPeriodization

open MeasureTheory Set ScreenedWeight
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm (naturalDistance)

noncomputable section

theorem naturalDistance_ge_of_radius_upper {h : ℝ → ℝ} {M : ℝ}
    (hh : Continuous h) (hpos : ∀ z, 0 < h z) (hmax : ∀ z, h z ≤ M) (x y : ℝ) :
    |y - x| / M ≤ naturalDistance h x y := by
  have hc : Continuous (fun z => (h z)⁻¹) := hh.inv₀ (fun z => (hpos z).ne')
  have hOrd (u v : ℝ) (huv : u ≤ v) : (v - u) / M ≤ naturalDistance h u v := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (f := fun _ => M⁻¹) huv
      intervalIntegrable_const (hc.intervalIntegrable u v) (fun z _ => inv_anti₀ (hpos z) (hmax z))
    have hnonneg : 0 ≤ ∫ z in u..v, (h z)⁻¹ :=
      intervalIntegral.integral_nonneg_of_forall huv (fun z => inv_nonneg.mpr (hpos z).le)
    rw [naturalDistance, abs_of_nonneg hnonneg, div_eq_mul_inv]
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hmono
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact hOrd x y hxy
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hyx), naturalDistance,
      intervalIntegral.integral_symm y x, abs_neg]
    exact hOrd y x hyx

theorem screeningWeight_le_geometric {h : ℝ → ℝ} {M L μ z₀ z R : ℝ}
    (hh : Continuous h) (hpos : ∀ x, 0 < h x) (hM : 0 < M) (hmax : ∀ x, h x ≤ M)
    (hL : 0 < L) (hμ : 0 ≤ μ) (hR : |z - z₀| ≤ R) (k : ℤ) :
    screeningWeight h μ z₀ (z + (k : ℝ) * L) ≤
      Real.exp (μ * R / M) * (Real.exp (-μ * L / M)) ^ k.natAbs := by
  have hk : |(k : ℝ)| = (k.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hshift : (k.natAbs : ℝ) * L - R ≤ |z + (k : ℝ) * L - z₀| := by
    have h := abs_sub_le (z + (k : ℝ) * L) z₀ z
    rw [show z + (k : ℝ) * L - z = (k : ℝ) * L by ring,
      abs_mul, abs_of_pos hL, hk, abs_sub_comm z₀ z] at h
    linarith only [h, hR]
  have hDist := (div_le_div_of_nonneg_right hshift hM.le).trans
    (naturalDistance_ge_of_radius_upper hh hpos hmax z₀ (z + (k : ℝ) * L))
  rw [screeningWeight, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  calc
    _ ≤ -μ * (((k.natAbs : ℝ) * L - R) / M) :=
      mul_le_mul_of_nonpos_left hDist (neg_nonpos.mpr hμ)
    _ = _ := by ring

private theorem summable_natAbs_geometric {r : ℝ} (hr : 0 ≤ r) (hr₁ : r < 1) :
    Summable (fun k : ℤ => r ^ k.natAbs) := by
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa only [Int.natAbs_natCast] using summable_geometric_of_lt_one hr hr₁
  · simpa only [Int.natAbs_neg, Int.natAbs_natCast] using summable_geometric_of_lt_one hr hr₁

/-- The line weight has summable translates at every point. -/
theorem summable_screeningWeight_translates {h : ℝ → ℝ} {M L μ z₀ z : ℝ}
    (hh : Continuous h) (hpos : ∀ x, 0 < h x) (hM : 0 < M) (hmax : ∀ x, h x ≤ M)
    (hL : 0 < L) (hμ : 0 < μ) :
    Summable (fun k : ℤ => screeningWeight h μ z₀ (z + (k : ℝ) * L)) := by
  have hr : Real.exp (-μ * L / M) < 1 := by
    rw [← Real.exp_zero, Real.exp_lt_exp]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (neg_neg_of_pos hμ) hL) hM
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (screeningWeight_le_geometric hh hpos hM hmax hL hμ.le le_rfl)
    ((summable_natAbs_geometric (Real.exp_pos _).le hr).mul_left (Real.exp (μ * |z - z₀| / M)))

theorem summable_screeningWeight_deriv_translates {h : ℝ → ℝ} {m M L μ z₀ z : ℝ}
    (hh : Continuous h) (hm : 0 < m) (hmin : ∀ x, m ≤ h x) (hM : 0 < M)
    (hmax : ∀ x, h x ≤ M) (hL : 0 < L) (hμ : 0 < μ)
    (hz : ∀ k : ℤ, z + (k : ℝ) * L ≠ z₀) :
    Summable (fun k : ℤ => |deriv (screeningWeight h μ z₀) (z + (k : ℝ) * L)|) := by
  have hpos (x : ℝ) : 0 < h x := hm.trans_le (hmin x)
  have hs := summable_screeningWeight_translates (z := z) (z₀ := z₀) hh hpos hM hmax hL hμ
  refine Summable.of_nonneg_of_le (fun _ => abs_nonneg _) (fun k => ?_) (hs.mul_left (μ / m))
  have hDer := abs_deriv_screeningWeight hh hpos hμ.le (hz k)
  change |deriv (screeningWeight h μ z₀) (z + (k : ℝ) * L)| ≤
    μ / m * screeningWeight h μ z₀ (z + (k : ℝ) * L)
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hm).mpr
  calc
    _ ≤ h (z + (k : ℝ) * L) * |deriv (screeningWeight h μ z₀) (z + (k : ℝ) * L)| := by
      rw [mul_comm _ m]
      exact mul_le_mul_of_nonneg_right (hmin _) (abs_nonneg _)
    _ = μ * screeningWeight h μ z₀ (z + (k : ℝ) * L) := hDer

theorem periodic_radius_weight_summability {h : ℝ → ℝ} {L μ z₀ : ℝ}
    (hh : Continuous h) (hpos : ∀ x, 0 < h x) (hL : 0 < L) (hμ : 0 < μ)
    (hPeriod : Function.Periodic h L) (z : ℝ) :
    (Summable fun k : ℤ => screeningWeight h μ z₀ (z + (k : ℝ) * L)) ∧
    ((∀ k : ℤ, z + (k : ℝ) * L ≠ z₀) →
      Summable fun k : ℤ => |deriv (screeningWeight h μ z₀) (z + (k : ℝ) * L)|) := by
  have hK := hPeriod.compact_of_continuous hL.ne' hh
  obtain ⟨m, hm, hLeast⟩ := hK.exists_isLeast (show (range h).Nonempty from ⟨h 0, mem_range_self 0⟩)
  obtain ⟨M, hM⟩ := hK.bddAbove
  obtain ⟨x, hx⟩ := hm
  have hm₀ : 0 < m := hx ▸ hpos x
  have hM₀ : 0 < M := (hpos 0).trans_le (hM (mem_range_self 0))
  have hmax (y : ℝ) : h y ≤ M := hM (mem_range_self y)
  have hmin (y : ℝ) : m ≤ h y := hLeast (mem_range_self y)
  exact ⟨summable_screeningWeight_translates hh hpos hM₀ hmax hL hμ,
    fun hz => summable_screeningWeight_deriv_translates hh hm₀ hmin hM₀ hmax hL hμ hz⟩

def periodizedScreeningWeight (h : ℝ → ℝ) (μ z₀ L z : ℝ) : ℝ :=
  ∑' k : ℤ, screeningWeight h μ z₀ (z + (k : ℝ) * L)

theorem periodic_periodizedScreeningWeight (h : ℝ → ℝ) (μ z₀ L : ℝ) :
    Function.Periodic (periodizedScreeningWeight h μ z₀ L) L := by
  intro z
  change (∑' k : ℤ, screeningWeight h μ z₀ (z + L + (k : ℝ) * L)) =
    ∑' k : ℤ, screeningWeight h μ z₀ (z + (k : ℝ) * L)
  calc
    _ = ∑' k : ℤ, screeningWeight h μ z₀ (z + ((Equiv.addRight (1 : ℤ) k : ℤ) : ℝ) * L) := by
      apply tsum_congr
      intro k
      congr 1
      simp only [Equiv.coe_addRight, Int.cast_add, Int.cast_one]
      ring
    _ = _ := (Equiv.addRight (1 : ℤ)).tsum_eq (fun k : ℤ => screeningWeight h μ z₀ (z + (k : ℝ) * L))

private theorem integral_unit_periodization_eq {f : ℝ → ℝ} (hf : Integrable f) :
    (∫ x in (0 : ℝ)..1, ∑' k : ℤ, f (x + k)) = ∫ x, f x := by
  have hInt (k : ℤ) : Integrable (fun x : ℝ => f (x + k)) (volume.restrict (Ioc 0 1)) :=
    (hf.comp_add_right (k : ℝ)).integrableOn
  have hSumNorm : Summable (fun k : ℤ => ∫ x in Ioc (0 : ℝ) 1, ‖f (x + k)‖) := by
    simpa only [intervalIntegral.integral_of_le zero_le_one] using
      hf.norm.hasSum_intervalIntegral_comp_add_int.summable
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_tsum_of_summable_integral_norm hInt hSumNorm]
  simpa only [intervalIntegral.integral_of_le zero_le_one] using hf.hasSum_intervalIntegral_comp_add_int.tsum_eq

/-- Integration over one period of the translate sum recovers the line integral. -/
theorem integral_periodization_eq {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Integrable f) :
    (∫ x in (0 : ℝ)..L, ∑' k : ℤ, f (x + (k : ℝ) * L)) = ∫ x, f x := by
  let g (u : ℝ) := f (L * u)
  let per (x : ℝ) := ∑' k : ℤ, f (x + (k : ℝ) * L)
  have hInt : Integrable g := hf.comp_mul_left' hL.ne'
  have hPeriod (u : ℝ) : per (L * u) = ∑' k : ℤ, g (u + k) := by
    unfold per g
    apply tsum_congr
    intro k
    rw [mul_add, mul_comm L (k : ℝ)]
  change (∫ x in (0 : ℝ)..L, per x) = _
  rw [← show L * (∫ u in (0 : ℝ)..1, per (L * u)) = ∫ x in (0 : ℝ)..L, per x by
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left (f := per) (a := (0 : ℝ)) (b := 1) L]
  simp_rw [hPeriod]
  rw [integral_unit_periodization_eq hInt]
  unfold g
  rw [Measure.integral_comp_mul_left, smul_eq_mul, abs_of_pos (inv_pos.mpr hL), ← mul_assoc,
    mul_inv_cancel₀ hL.ne', one_mul]

/-- A periodic factor can be paired with a translate sum on one period. -/
theorem integral_periodized_mul_eq {f q : ℝ → ℝ} {L : ℝ} (hL : 0 < L)
    (hq : Function.Periodic q L) (hInt : Integrable (fun x => f x * q x)) :
    (∫ x in (0 : ℝ)..L, (∑' k : ℤ, f (x + (k : ℝ) * L)) * q x) = ∫ x, f x * q x := by
  have heq (x : ℝ) : (∑' k : ℤ, f (x + (k : ℝ) * L)) * q x =
      ∑' k : ℤ, f (x + (k : ℝ) * L) * q (x + (k : ℝ) * L) := by
    rw [← tsum_mul_right]
    exact tsum_congr fun k => by rw [hq.int_mul k x]
  simp_rw [heq]
  exact integral_periodization_eq hL hInt

/-- Integration of the periodized screen against a periodic factor. -/
theorem integral_periodizedScreeningWeight_mul_eq {h q : ℝ → ℝ} {L μ z₀ : ℝ} (hL : 0 < L)
    (hq : Function.Periodic q L) (hInt : Integrable (fun x => screeningWeight h μ z₀ x * q x)) :
    (∫ x in (0 : ℝ)..L, periodizedScreeningWeight h μ z₀ L x * q x) =
      ∫ x, screeningWeight h μ z₀ x * q x :=
  integral_periodized_mul_eq hL hq hInt

end

end DropFormation.Manuscript.AppB.ScreenedPeriodization
