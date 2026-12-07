import Mathlib.Algebra.Group.End
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.IntermediateValue

/-!
# The variable-radius tiling for the screened strain estimate

Adjacent intervals match by the two increasing endpoint maps. A positive
lower radius bounds the step in the sequence of endpoints from below.
-/

namespace DropFormation.Manuscript.AppB.ScreenedTiling

open Set

noncomputable def leftEndpoint (h : ℝ → ℝ) (c : ℝ) : ℝ := c - h c / 2

noncomputable def rightEndpoint (h : ℝ → ℝ) (c : ℝ) : ℝ := c + h c / 2

/-- Half-open tiles assign each endpoint to exactly one tile. -/
def innerTile (h : ℝ → ℝ) (c : ℝ) : Set ℝ := Ico (leftEndpoint h c) (rightEndpoint h c)

def doubledTile (h : ℝ → ℝ) (c : ℝ) : Set ℝ := Ioo (c - h c) (c + h c)

structure RadiusTiling (h : ℝ → ℝ) where
  centre : ℤ → ℝ
  adjacent : ∀ j, leftEndpoint h (centre (j + 1)) = rightEndpoint h (centre j)
  disjoint : Pairwise (fun i j => Disjoint (innerTile h (centre i)) (innerTile h (centre j)))
  covers : ∀ z : ℝ, ∃ j : ℤ, z ∈ innerTile h (centre j)

private theorem endpoint_strictMono {h : ℝ → ℝ} {δ : ℝ} (hδ : δ < 2)
    (hLip : ∀ x y, |h x - h y| ≤ δ * |x - y|) :
    StrictMono (leftEndpoint h) ∧ StrictMono (rightEndpoint h) := by
  constructor <;> intro x y hxy
  all_goals
    have hDiff := abs_le.mp (hLip y x)
    rw [abs_of_pos (sub_pos.mpr hxy)] at hDiff
    have hProd := mul_pos (sub_pos.mpr hδ) (sub_pos.mpr hxy)
    dsimp only [leftEndpoint, rightEndpoint]
    nlinarith only [hDiff.1, hDiff.2, hProd]

private theorem endpoint_surjective {h : ℝ → ℝ} {H : ℝ} (hH : 0 ≤ H)
    (hcont : Continuous h) (hpos : ∀ x, 0 ≤ h x) (hmax : ∀ x, h x ≤ H) :
    Function.Surjective (leftEndpoint h) ∧ Function.Surjective (rightEndpoint h) := by
  have hAux (f : ℝ → ℝ) (hf : Continuous f) (hb : ∀ x, |f x - x| ≤ H / 2) :
      Function.Surjective f := by
    intro y
    have hlo := (abs_le.mp (hb (y - H))).2
    have hhi := (abs_le.mp (hb (y + H))).1
    have hlef : f (y - H) ≤ y := by linarith
    have hrig : y ≤ f (y + H) := by linarith
    obtain ⟨x, -, hx⟩ := intermediate_value_Icc (by linarith : y - H ≤ y + H)
      hf.continuousOn (show y ∈ Icc (f (y - H)) (f (y + H)) from ⟨hlef, hrig⟩)
    exact ⟨x, hx⟩
  refine ⟨hAux _ (continuous_id.sub (hcont.div_const 2)) ?_,
    hAux _ (continuous_id.add (hcont.div_const 2)) ?_⟩
  · intro x
    rw [leftEndpoint, show x - h x / 2 - x = -(h x / 2) by ring, abs_neg,
      abs_of_nonneg (div_nonneg (hpos x) (by norm_num))]
    exact div_le_div_of_nonneg_right (hmax x) (by norm_num)
  · intro x
    rw [rightEndpoint, show x + h x / 2 - x = h x / 2 by ring,
      abs_of_nonneg (div_nonneg (hpos x) (by norm_num))]
    exact div_le_div_of_nonneg_right (hmax x) (by norm_num)

private theorem exists_Ico_of_uniform_gap {a : ℤ → ℝ} {m : ℝ} (hm : 0 < m)
    (hgap : ∀ j, a j + m ≤ a (j + 1)) (x : ℝ) :
    ∃ j : ℤ, x ∈ Ico (a j) (a (j + 1)) := by
  have hmono : Monotone a := monotone_int_of_le_succ (fun j => by linarith only [hgap j, hm])
  have hstep : Monotone (fun j : ℤ => a j - m * (j : ℝ)) := by
    apply monotone_int_of_le_succ
    intro j
    push_cast
    linarith only [hgap j]
  obtain ⟨i, hi⟩ := exists_int_lt (min ((x - a 0) / m) 0)
  obtain ⟨k, hk⟩ := exists_int_gt (max ((x - a 0) / m) 0)
  have hi₀ : i ≤ 0 := by exact_mod_cast (hi.trans_le (min_le_right _ _)).le
  have hk₀ : 0 ≤ k := by exact_mod_cast ((le_max_right _ _).trans_lt hk).le
  have hiX : a i ≤ x := by
    have hi' := (lt_div_iff₀ hm).mp (hi.trans_le (min_le_left _ _))
    have hI := hstep hi₀
    simp only [Int.cast_zero, mul_zero, sub_zero] at hI
    linarith only [hI, hi', mul_comm (i : ℝ) m]
  have hkX : x < a k := by
    have hk' := (div_lt_iff₀ hm).mp ((le_max_left _ _).trans_lt hk)
    have hK := hstep hk₀
    simp only [Int.cast_zero, mul_zero, sub_zero] at hK
    linarith only [hK, hk', mul_comm (k : ℝ) m]
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd (P := fun j => a j ≤ x)
    ⟨k, fun j hx => by
      by_contra! hlt
      exact (hkX.trans_le (hmono hlt.le)).not_ge hx⟩ ⟨i, hiX⟩
  exact ⟨j, hj, lt_of_not_ge fun hbad => (Int.lt_add_one_iff.mpr le_rfl).not_ge (hmax _ hbad)⟩

/-- Matching the endpoints by an integer orbit gives a tiling with any prescribed initial centre. -/
theorem exists_tiling {h : ℝ → ℝ} {m M δ : ℝ} (hm : 0 < m) (hδ : δ < 2)
    (hcont : Continuous h) (hmin : ∀ x, m ≤ h x) (hmax : ∀ x, h x ≤ M)
    (hLip : ∀ x y, |h x - h y| ≤ δ * |x - y|) (c₀ : ℝ) :
    ∃ T : RadiusTiling h, T.centre 0 = c₀ := by
  have hM : 0 ≤ M := (hm.le.trans (hmin 0)).trans (hmax 0)
  have hpos (x : ℝ) : 0 ≤ h x := hm.le.trans (hmin x)
  obtain ⟨hmL, hmR⟩ := endpoint_strictMono hδ hLip
  obtain ⟨hsL, hsR⟩ := endpoint_surjective hM hcont hpos hmax
  let left := hmL.orderIsoOfSurjective _ hsL
  let right := hmR.orderIsoOfSurjective _ hsR
  let step := (right.trans left.symm).toEquiv
  let c (j : ℤ) := (step ^ j) c₀
  have hAdj (j : ℤ) : leftEndpoint h (c (j + 1)) = rightEndpoint h (c j) := by
    have hStep (x : ℝ) : leftEndpoint h (step x) = rightEndpoint h x :=
      left.apply_symm_apply (right x)
    have hc : c (j + 1) = step (c j) := by
      dsimp only [c]
      rw [add_comm j 1, zpow_add, zpow_one, Equiv.Perm.mul_apply]
    rw [hc, hStep]
  let a (j : ℤ) := leftEndpoint h (c j)
  have hGap (j : ℤ) : a j + m ≤ a (j + 1) := by
    change leftEndpoint h (c j) + m ≤ leftEndpoint h (c (j + 1))
    rw [hAdj j, leftEndpoint, rightEndpoint]
    linarith only [hmin (c j)]
  have ha : StrictMono a := strictMono_int_of_lt_succ fun j => by linarith only [hGap j, hm]
  have hDisj : Pairwise (fun i j => Disjoint (innerTile h (c i)) (innerTile h (c j))) := by
    have hOrdered (i j : ℤ) (hij : i < j) :
        Disjoint (innerTile h (c i)) (innerTile h (c j)) := by
      have he := ha.monotone (show i + 1 ≤ j by omega)
      change leftEndpoint h (c (i + 1)) ≤ leftEndpoint h (c j) at he
      rw [hAdj] at he
      refine Set.disjoint_left.mpr fun z hi hj => ?_
      exact hi.2.not_ge (he.trans hj.1)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact hOrdered i j hij
    · exact (hOrdered j i hji).symm
  refine ⟨⟨c, hAdj, hDisj, fun z => ?_⟩, by simp [c]⟩
  obtain ⟨j, hj⟩ := exists_Ico_of_uniform_gap hm hGap z
  refine ⟨j, hj.1, ?_⟩
  simpa only [a, hAdj] using hj.2

/-- The bounds needed for the tiling follow from compactness of the periodic radius range. -/
theorem exists_periodic_tiling {h : ℝ → ℝ} {L δ : ℝ}
    (hL : 0 < L) (hδ : δ < 2) (hperiod : Function.Periodic h L) (hcont : Continuous h)
    (hpos : ∀ x, 0 < h x) (hLip : ∀ x y, |h x - h y| ≤ δ * |x - y|) (c₀ : ℝ) :
    ∃ T : RadiusTiling h, T.centre 0 = c₀ := by
  have hK := hperiod.compact_of_continuous hL.ne' hcont
  have hNE : (range h).Nonempty := ⟨h 0, mem_range_self 0⟩
  obtain ⟨m, hm, hLeast⟩ := hK.exists_isLeast hNE
  obtain ⟨M, hM⟩ := hK.bddAbove
  obtain ⟨x, hx⟩ := hm
  have hm₀ : 0 < m := hx ▸ hpos x
  exact exists_tiling hm₀ hδ hcont (fun z => hLeast (mem_range_self z))
    (fun z => hM (mem_range_self z)) hLip c₀

/-- The pointwise slope bound supplies the Lipschitz inequality on the lift. -/
theorem radius_lipschitz_of_deriv {h : ℝ → ℝ} {δ : ℝ} (hh : Differentiable ℝ h)
    (hd : ∀ x, |deriv h x| ≤ δ) (x y : ℝ) : |h x - h y| ≤ δ * |x - y| := by
  simpa only [Real.norm_eq_abs] using
    (Convex.norm_image_sub_le_of_norm_deriv_le (s := univ)
      (fun p _ => hh p) (fun p _ => by simpa only [Real.norm_eq_abs] using hd p)
      convex_univ (mem_univ y) (mem_univ x))

theorem exists_periodic_tiling_of_deriv {h : ℝ → ℝ} {L δ : ℝ}
    (hL : 0 < L) (hδ : δ < 2) (hperiod : Function.Periodic h L) (hh : Differentiable ℝ h)
    (hpos : ∀ x, 0 < h x) (hd : ∀ x, |deriv h x| ≤ δ) (c₀ : ℝ) :
    ∃ T : RadiusTiling h, T.centre 0 = c₀ :=
  exists_periodic_tiling hL hδ hperiod hh.continuous hpos (radius_lipschitz_of_deriv hh hd) c₀

end DropFormation.Manuscript.AppB.ScreenedTiling
