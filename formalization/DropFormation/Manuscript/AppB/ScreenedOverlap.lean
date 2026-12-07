import DropFormation.Manuscript.AppB.ScreenedTiling
import Mathlib.Data.ENNReal.BigOperators
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Overlap of the variable-radius tiles

Each doubled tile through a point has radius comparable to the radius at
that point. The corresponding disjoint inner tiles fit in a bounded interval.
-/

namespace DropFormation.Manuscript.AppB.ScreenedTiling

open MeasureTheory Set
open scoped BigOperators ENNReal

theorem abs_sub_le_of_mem_innerTile {h : ℝ → ℝ} {c x : ℝ} (hx : x ∈ innerTile h c) :
    |x - c| ≤ h c / 2 := by
  rcases hx with ⟨hlo, hhi⟩
  change c - h c / 2 ≤ x at hlo
  change x < c + h c / 2 at hhi
  exact abs_le.mpr ⟨by linarith only [hlo], by linarith only [hhi]⟩

theorem radius_comparable_of_mem_doubledTile {h : ℝ → ℝ} {δ c z : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 40) (hc : 0 ≤ h c)
    (hLip : ∀ x y, |h x - h y| ≤ δ * |x - y|) (hz : z ∈ doubledTile h c) :
    h z / 2 ≤ h c ∧ h c ≤ 2 * h z := by
  have hzDist : |z - c| ≤ h c := by
    exact abs_le.mpr ⟨by linarith only [hz.1], by linarith only [hz.2]⟩
  have hDiff := abs_le.mp ((hLip z c).trans (mul_le_mul_of_nonneg_left hzDist hδ₀))
  have hδc := mul_le_mul_of_nonneg_right hδ hc
  constructor <;> linarith only [hDiff.1, hDiff.2, hδc, hc]

theorem sum_inner_lengths_le_of_subset_Icc {h : ℝ → ℝ} (T : RadiusTiling h)
    (hpos : ∀ z, 0 < h z) (J : Finset ℤ) {a b : ℝ} (hab : a ≤ b)
    (hSub : (⋃ j ∈ J, innerTile h (T.centre j)) ⊆ Icc a b) :
    (∑ j ∈ J, h (T.centre j)) ≤ b - a := by
  have hV := measure_mono (μ := volume) hSub
  have hP : (J : Set ℤ).PairwiseDisjoint (fun j => innerTile h (T.centre j)) :=
    fun _ _ _ _ hne => T.disjoint hne
  rw [measure_biUnion_finset hP (fun _ _ => measurableSet_Ico), Real.volume_Icc] at hV
  have hMeas : (∑ j ∈ J, ENNReal.ofReal (h (T.centre j))) ≤ ENNReal.ofReal (b - a) := by
    simpa only [innerTile, Real.volume_Ico, rightEndpoint, leftEndpoint,
      show ∀ c : ℝ, c + h c / 2 - (c - h c / 2) = h c from fun _ => by ring] using hV
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => (hpos _).le)] at hMeas
  exact (ENNReal.ofReal_le_ofReal_iff (sub_nonneg.mpr hab)).mp hMeas

/-- A uniform overlap bound for doubled slabs, obtained by adding the disjoint inner lengths. -/
theorem doubledTile_overlap {h : ℝ → ℝ} {δ : ℝ} (T : RadiusTiling h)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 40) (hpos : ∀ z, 0 < h z)
    (hLip : ∀ x y, |h x - h y| ≤ δ * |x - y|) (z : ℝ) (J : Finset ℤ)
    (hJ : ∀ j ∈ J, z ∈ doubledTile h (T.centre j)) : J.card ≤ 12 := by
  have hComp (j : ℤ) (hj : j ∈ J) : h z / 2 ≤ h (T.centre j) ∧ h (T.centre j) ≤ 2 * h z :=
    radius_comparable_of_mem_doubledTile hδ₀ hδ (hpos _).le hLip (hJ j hj)
  have hSub : (⋃ j ∈ J, innerTile h (T.centre j)) ⊆ Icc (z - 3 * h z) (z + 3 * h z) := by
    intro x hx
    obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
    have hzj := hJ j hj
    have hdist := abs_le.mp (abs_sub_le_of_mem_innerTile hxj)
    have hrad := (hComp j hj).2
    exact ⟨by linarith only [hzj.2, hdist.1, hrad], by linarith only [hzj.1, hdist.2, hrad]⟩
  have hEnds : z - 3 * h z ≤ z + 3 * h z := by linarith only [hpos z]
  have hSum := sum_inner_lengths_le_of_subset_Icc T hpos J hEnds hSub
  rw [show z + 3 * h z - (z - 3 * h z) = 6 * h z by ring] at hSum
  have hCard : (J.card : ℝ) * (h z / 2) ≤ 6 * h z := by
    calc
      _ = ∑ _j ∈ J, h z / 2 := by simp
      _ ≤ ∑ j ∈ J, h (T.centre j) := Finset.sum_le_sum fun j hj => (hComp j hj).1
      _ ≤ _ := hSum
  have hRewrite : 6 * h z = 12 * (h z / 2) := by ring
  rw [hRewrite] at hCard
  have hc := le_of_mul_le_mul_right hCard (div_pos (hpos z) (by norm_num))
  exact_mod_cast hc

theorem finite_doubledTiles_at {h : ℝ → ℝ} {δ : ℝ} (T : RadiusTiling h)
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 40) (hpos : ∀ z, 0 < h z)
    (hLip : ∀ x y, |h x - h y| ≤ δ * |x - y|) (z : ℝ) :
    {j : ℤ | z ∈ doubledTile h (T.centre j)}.Finite := by
  by_contra hInf
  obtain ⟨J, hsub, hcard⟩ := Set.Infinite.exists_subset_card_eq hInf 13
  have hbound := doubledTile_overlap T hδ₀ hδ hpos hLip z J (fun j hj => hsub hj)
  omega

/-- Inner tiles meeting the comparison window stay in its enlarged interval. -/
theorem innerTile_subset_expanded_window {h : ℝ → ℝ} {δ c z x R M : ℝ}
    (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 400) (hR : 0 < R)
    (hLip : ∀ u v, |h u - h v| ≤ δ * |u - v|) (hx : x ∈ innerTile h c)
    (hxWin : |x - z| < M * R) (hxHeight : h x ≤ 2 * R) :
    h c ≤ (2.01 : ℝ) * R ∧ |c - z| < (M + 2.01) * R ∧
    innerTile h c ⊆ Ioo (z - (M + 2.01) * R) (z + (M + 2.01) * R) := by
  have hxc := abs_sub_le_of_mem_innerTile hx
  have hc : 0 ≤ h c := by linarith only [hxc, abs_nonneg (x - c)]
  have hDiff := (abs_le.mp ((hLip x c).trans (mul_le_mul_of_nonneg_left hxc hδ₀))).1
  have hδc := mul_le_mul_of_nonneg_right hδ (by positivity : 0 ≤ h c / 2)
  have hcR : h c ≤ (2.01 : ℝ) * R := by
    linarith only [hDiff, hδc, hxHeight, hR]
  refine ⟨hcR, ?_, ?_⟩
  · have h := abs_sub_le c x z
    rw [abs_sub_comm c x] at h
    nlinarith only [h, hxc, hxWin, hcR, hR]
  · intro y hy
    have hyc := abs_sub_le_of_mem_innerTile hy
    have hyx := abs_sub_le y c x
    rw [abs_sub_comm c x] at hyx
    have hyz := abs_sub_le y x z
    have hb : |y - z| < (M + 2.01) * R := by
      nlinarith only [hyc, hyx, hyz, hxc, hxWin, hcR]
    rcases abs_lt.mp hb with ⟨hlo, hhi⟩
    exact ⟨by linarith only [hlo], by linarith only [hhi]⟩

/-- The lengths of all the inner tiles in the window are summable, with the expanded-window bound. -/
theorem finite_window_tiles_and_sum_lengths {h : ℝ → ℝ} (T : RadiusTiling h)
    {δ z R M m : ℝ} (hδ₀ : 0 ≤ δ) (hδ : δ ≤ 1 / 400) (hR : 0 < R) (hM : 0 ≤ M)
    (hm : 0 < m) (hmin : ∀ x, m ≤ h x)
    (hLip : ∀ u v, |h u - h v| ≤ δ * |u - v|)
    (hBand : ∀ x, |x - z| < M * R → h x ≤ 2 * R) :
    ∃ J : Finset ℤ,
      (∀ j, j ∈ J ↔ ∃ x ∈ innerTile h (T.centre j), |x - z| < M * R) ∧
      (∑ j ∈ J, h (T.centre j)) ≤ 2 * (M + 2.01) * R := by
  classical
  let S : Set ℤ := {j | ∃ x ∈ innerTile h (T.centre j), |x - z| < M * R}
  let B := (M + 2.01) * R
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hAny (J : Finset ℤ) (hJ : (J : Set ℤ) ⊆ S) : (∑ j ∈ J, h (T.centre j)) ≤ 2 * B := by
    have hSub : (⋃ j ∈ J, innerTile h (T.centre j)) ⊆ Icc (z - B) (z + B) := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
      obtain ⟨y, hyj, hy⟩ := hJ hj
      have hxB := (innerTile_subset_expanded_window hδ₀ hδ hR hLip hyj hy (hBand y hy)).2.2 hxj
      exact ⟨hxB.1.le, hxB.2.le⟩
    have hEnds : z - B ≤ z + B := by linarith only [hB]
    have h := sum_inner_lengths_le_of_subset_Icc T (fun x => hm.trans_le (hmin x)) J hEnds hSub
    rw [show z + B - (z - B) = 2 * B by ring] at h
    exact h
  have hF : S.Finite := by
    by_contra hInf
    obtain ⟨n, hn⟩ := exists_nat_gt (2 * B / m)
    obtain ⟨J, hJ, hCard⟩ := Set.Infinite.exists_subset_card_eq hInf n
    have hLo : (n : ℝ) * m ≤ ∑ j ∈ J, h (T.centre j) := by
      rw [← hCard]
      calc
        _ = ∑ _j ∈ J, m := by simp
        _ ≤ _ := Finset.sum_le_sum fun j _ => hmin (T.centre j)
    exact ((div_lt_iff₀ hm).mp hn).not_ge (hLo.trans (hAny J hJ))
  refine ⟨hF.toFinset, fun j => hF.mem_toFinset, ?_⟩
  rw [show 2 * (M + 2.01) * R = 2 * B by dsimp only [B]; ring]
  exact hAny hF.toFinset (by rw [hF.coe_toFinset])

end DropFormation.Manuscript.AppB.ScreenedTiling
