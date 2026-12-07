import DropFormation.Manuscript.S05.Theorem02FirstContact
import DropFormation.Manuscript.S06.Prop01HolderCalculus

/-!
# The derivative bounds on a full induction window

The four low orders follow from the window hypotheses. The high orders
come from the compact induction quantity and affine recentering.
-/

open Set
open scoped ContDiff

namespace DropFormation.Manuscript.S05.Theorem02InductionBounds

open Theorem02FirstContact Theorem02HolderNorm Theorem02InductionQuantity Theorem02WindowHypotheses
open S06.Prop01HolderCalculus (HolderBound abs_sub_le_of_derivative_bound)

/-- The fixed-centre jet norm is continuous up to the terminal time. -/
theorem continuousOn_jetNorm {L α A K KE BD M₂ : ℝ} (F : WindowFamily L α A K KE BD M₂)
    (hα : 0 < α) (hα₁ : α < 1) (z : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj₁₀ : j ≤ 10) :
    ContinuousOn (fun t => F.jetNorm t z j) (Icc 0 F.tb) := by
  let Time := Icc (0 : ℝ) F.tb
  obtain ⟨_, _, hMod⟩ := exists_centerChart_holder_bound hα.le hα₁.le F.end_nonneg
    F.h F.graph_continuous F.graph_positive hj hj₁₀
  have hNorm := continuous_holderNorm (div_nonneg hα.le (by norm_num)) (half_lt_self hα)
    (continuous_centerChart_derivative F.h F.graph_continuous F.graph_positive hj hj₁₀)
    (fun (p : Time × ℝ) x y _ _ => hMod p.1.1 p.1.2 p.2 x y)
  rw [continuousOn_iff_continuous_domRestrict]
  have hz : Continuous (fun _ : Time => z) := continuous_const
  exact (hNorm.comp (continuous_id.prodMk hz)).congr (fun _ => rfl)

/-- The early face controls the physical initial jet at any lifted centre. -/
theorem initial_jetNorm_le {L α A K KE BD M₂ : ℝ} (F : WindowFamily L α A K KE BD M₂)
    (hα : 0 < α) (hα₁ : α < 1) (hBD : 0 ≤ BD) (hM₂ : 1 ≤ M₂)
    (hSmall : F.scalesAtMost (Real.exp (-2))) (z : ℝ) {j : ℕ} (hj₅ : 5 ≤ j) (hj₁₀ : j ≤ 10) :
    F.jetNorm 0 z j ≤ (3 * BD) * (F.u 0 z) ^ (4 + α) := by
  let : Fact (0 < L) := ⟨F.period_pos⟩
  have h0 : (0 : ℝ) ∈ Icc 0 F.tb := ⟨le_rfl, F.end_nonneg⟩
  have hScore := continuousOn_centreScore hα hα₁ F.end_nonneg F.h F.u F.graph_continuous
    F.graph_positive F.scale_continuous F.scale_positive
  have hAtZero := chartScore_le_inductionQuantity F.h F.u hScore h0 ⟨le_rfl, le_rfl⟩
    (F.scale_periodic 0 h0) hj₅ hj₁₀ (z := z)
  have hN := hAtZero.trans (F.inductionQuantity_zero_le hα hα₁ hBD hM₂ hSmall)
  have hu := F.scale_positive 0 h0 z
  change (F.u 0 z) ^ (-(4 + α)) * F.jetNorm 0 z j ≤ 3 * BD at hN
  rw [Real.rpow_neg hu.le, inv_mul_eq_div] at hN
  exact (div_le_iff₀ (Real.rpow_pos_of_pos hu _)).mp hN

/-- Bounds obtained by differentiating at interior times pass to the
terminal slice in the fixed-centre norm. -/
theorem tenthEstimate_of_before_terminal {L α A K KE BD M₂ : ℝ}
    (F : WindowFamily L α A K KE BD M₂) (hα : 0 < α) (hα₁ : α < 1)
    {C B T : ℝ} (hT : T ∈ Icc 0 F.tb)
    (hZero : ∀ z, F.jetNorm 0 z 10 ≤ C * (F.u 0 z) ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ)))
    (hInterior : ∀ t ∈ Icc 0 T, 0 < t → t < F.tb → ∀ z,
      F.jetNorm t z 10 ≤ C * (F.u t z) ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))) :
    F.TenthEstimate C B T := by
  intro t ht z
  by_cases ht₀ : t = 0
  · simpa only [ht₀] using hZero z
  have htPos : 0 < t := lt_of_le_of_ne ht.1 (fun h => ht₀ h.symm)
  by_cases hBefore : t < F.tb
  · exact hInterior t ht htPos hBefore z
  have htEq : t = F.tb := le_antisymm (ht.2.trans hT.2) (le_of_not_gt hBefore)
  have hTeq : T = F.tb := le_antisymm hT.2 (htEq ▸ ht.2)
  have htb : 0 < F.tb := htPos.trans_le (ht.2.trans hT.2)
  rw [htEq]
  let G (s : ℝ) := C * (F.u s z) ^ (4 + α) * (1 + BD + (1 + B) ^ (5 / 6 : ℝ))
  have hu : ContinuousOn (fun s => F.u s z) (Icc 0 F.tb) :=
    F.scale_continuous.comp (continuous_id.prodMk continuous_const).continuousOn
      (fun s hs => ⟨hs, mem_univ z⟩)
  have hG : ContinuousOn G (Icc 0 F.tb) :=
    (continuousOn_const.mul (hu.rpow_const (fun _ _ => Or.inr (by linarith only [hα])))).mul
      continuousOn_const
  have hClosure : closure (Ioo (0 : ℝ) F.tb) = Icc 0 F.tb := closure_Ioo htb.ne
  apply le_on_closure (s := Ioo (0 : ℝ) F.tb) (f := fun s => F.jetNorm s z 10) (g := G)
  · intro s hs
    exact hInterior s ⟨hs.1.le, hs.2.le.trans_eq hTeq.symm⟩ hs.1 hs.2 z
  · rw [hClosure]
    exact continuousOn_jetNorm F hα hα₁ z (by decide) le_rfl
  · rw [hClosure]
    exact hG
  · rw [hClosure]
    exact ⟨htb.le, le_rfl⟩

theorem lowDerivative_holderBounds {b : ℝ → ℝ} {M ε α : ℝ}
    (hb : ContDiff ℝ 10 b) (hε : 0 < ε) (hε₁ : ε ≤ 1) (hα : 0 ≤ α) (hα₁ : α ≤ 1)
    (hLow : ∀ x ∈ Icc (-M) M, ∀ j : ℕ, 1 ≤ j → j ≤ 4 → |iteratedDeriv j b x| ≤ ε ^ j)
    (hFourth : ∀ x ∈ Icc (-M) M, ∀ y ∈ Icc (-M) M, |x - y| ≤ 1 →
      |iteratedDeriv 4 b x - iteratedDeriv 4 b y| ≤ ε ^ (4 + α) * |x - y| ^ α) :
    ∀ j : ℕ, 1 ≤ j → j ≤ 4 →
      HolderBound (Icc (-M) M) (α / 2) (2 * ε ^ j) (2 * ε ^ j) (iteratedDeriv j b) := by
  intro j hj hj₄
  have hE : 0 ≤ ε ^ j := pow_nonneg hε.le _
  have hTwoE : 0 ≤ 2 * ε ^ j := by positivity
  have hσ : 0 ≤ α / 2 := by linarith only [hα]
  have hσ₁ : α / 2 ≤ 1 := by linarith only [hα₁]
  refine ⟨hTwoE, hTwoE, fun x hx => (hLow x hx j hj hj₄).trans (by linarith only [hE]), ?_⟩
  intro x hx y hy
  have hPower : 0 ≤ |y - x| ^ (α / 2) := Real.rpow_nonneg (abs_nonneg _) _
  by_cases hNear : |y - x| ≤ 1
  · have hNearBound : |iteratedDeriv j b y - iteratedDeriv j b x| ≤ ε ^ j * |y - x| ^ (α / 2) := by
      rcases lt_or_eq_of_le hj₄ with hlt | rfl
      · have hDiff : Differentiable ℝ (iteratedDeriv j b) :=
          hb.differentiable_iteratedDeriv j (by exact_mod_cast (show j < 10 by omega))
        have hd (z : ℝ) (_ : z ∈ Icc (-M) M) :
            HasDerivWithinAt (iteratedDeriv j b) (iteratedDeriv (j + 1) b z) (Icc (-M) M) z :=
          ((hDiff z).hasDerivAt.congr_deriv (congrFun iteratedDeriv_succ z).symm).hasDerivWithinAt
        have hSlope (z : ℝ) (hz : z ∈ Icc (-M) M) : |iteratedDeriv (j + 1) b z| ≤ ε ^ j := by
          refine (hLow z hz (j + 1) (by omega) (by omega)).trans ?_
          rw [pow_succ]
          exact mul_le_of_le_one_right hE hε₁
        exact (abs_sub_le_of_derivative_bound (convex_Icc (-M) M) hd hSlope x hx y hy).trans
          (mul_le_mul_of_nonneg_left (Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hσ₁) hE)
      · have hEpow : ε ^ (4 + α) ≤ ε ^ (4 : ℕ) := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_ge hε hε₁ (by norm_num; linarith only [hα])
        have hDistpow : |y - x| ^ α ≤ |y - x| ^ (α / 2) :=
          Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg _) hNear hσ (by linarith only [hα])
        exact (hFourth y hy x hx hNear).trans
          (mul_le_mul hEpow hDistpow (Real.rpow_nonneg (abs_nonneg _) _) hE)
    exact hNearBound.trans (mul_le_mul_of_nonneg_right (by linarith only [hE]) hPower)
  · have hFar : 1 ≤ |y - x| ^ (α / 2) :=
      Real.one_le_rpow (lt_of_not_ge hNear).le hσ
    calc
      _ ≤ |iteratedDeriv j b y| + |iteratedDeriv j b x| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (iteratedDeriv j b y) (iteratedDeriv j b x)
      _ ≤ 2 * ε ^ j := (add_le_add (hLow y hy j hj hj₄) (hLow x hx j hj hj₄)).trans_eq
        (by ring)
      _ ≤ _ := le_mul_of_one_le_right hTwoE hFar

/-- The induction estimate simultaneously for all ten derivatives on
an actual normalized characteristic window. -/
theorem exists_window_induction_bounds {α A K BD M₂ : ℝ}
    (hα : 0 < α) (hα₁ : α < 1) (hA : 0 ≤ A) :
    ∃ C > (0 : ℝ), ∀ {L KE : ℝ} (F : WindowFamily L α A K KE BD M₂)
      {B T t₀ z₀ M τ : ℝ} {Z : ℝ → ℝ},
      0 ≤ B → T ∈ Icc 0 F.tb → t₀ ∈ Icc 0 T → inductionQuantity F.h F.u T ≤ B →
      WindowData (graphLift F.h) F.u (graphTension F.h F.velocity F.pressure)
        (graphMeanVelocity F.h F.velocity) Z (graphWindowVelocity F.h F.velocity Z t₀ z₀)
        t₀ z₀ α A K KE BD M₂ M →
      F.u t₀ z₀ ≤ 1 → τ ∈ normalizedTimes t₀ (graphLift F.h t₀ z₀) →
      ∀ j : ℕ, 1 ≤ j → j ≤ 10 →
        let b := windowChart (graphLift F.h) Z t₀ (graphLift F.h t₀ z₀) τ
        let D := C * (1 + B) * (F.u t₀ z₀) ^ min (j : ℝ) (4 + α)
        HolderBound (Icc (-M) M) (α / 2) D D (iteratedDeriv j b) := by
  let C := max (2 : ℝ) ((2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α))
  have hCbase : 2 ≤ C := le_max_left _ _
  have hC : 0 < C := zero_lt_two.trans_le hCbase
  refine ⟨C, hC, ?_⟩
  intro L KE F B T t₀ z₀ M τ Z hB hT ht₀ hN win hε₁ hτ j hj hj₁₀
  let ρ := graphLift F.h t₀ z₀
  let ε := F.u t₀ z₀
  let t := physicalTime t₀ ρ τ
  let b := windowChart (graphLift F.h) Z t₀ ρ τ
  have hb : ContDiff ℝ 10 b :=
    (((F.h t).property.1.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const ρ)
  have hε : 0 < ε := win.scale_pos
  have hOne : 1 ≤ 1 + B := by linarith only [hB]
  by_cases hj₄ : j ≤ 4
  · have hLow := lowDerivative_holderBounds hb hε hε₁ hα.le hα₁.le
      (fun x hx => win.derivatives τ hτ x (abs_le.mpr hx))
      (fun x hx y hy => win.fourth_modulus τ hτ x y (abs_le.mpr hx) (abs_le.mpr hy))
      j hj hj₄
    have hMin : min (j : ℝ) (4 + α) = (j : ℝ) := min_eq_left (by
      have hjR : (j : ℝ) ≤ 4 := by exact_mod_cast hj₄
      linarith only [hjR, hα])
    change HolderBound _ _ (C * (1 + B) * ε ^ min (j : ℝ) (4 + α))
      (C * (1 + B) * ε ^ min (j : ℝ) (4 + α)) (iteratedDeriv j b)
    rw [hMin, Real.rpow_natCast]
    have hCap : 2 * ε ^ j ≤ C * (1 + B) * ε ^ j :=
      mul_le_mul_of_nonneg_right
        (hCbase.trans (le_mul_of_one_le_right hC.le hOne)) (pow_nonneg hε.le _)
    exact hLow.weaken hCap hCap
  · obtain ⟨hHigh, hInc⟩ := F.highDerivative_bounds hα hα₁ hA hB hT ht₀ hN win hτ j
      (by omega) hj₁₀
    have hMin : min (j : ℝ) (4 + α) = 4 + α := min_eq_right (by
      have hjR : (5 : ℝ) ≤ j := by exact_mod_cast (show 5 ≤ j by omega)
      linarith only [hjR, hα₁])
    change HolderBound _ _ (C * (1 + B) * ε ^ min (j : ℝ) (4 + α))
      (C * (1 + B) * ε ^ min (j : ℝ) (4 + α)) (iteratedDeriv j b)
    rw [hMin]
    have hCap : (2 : ℝ) ^ (12 : ℕ) * (B * (A * ε) ^ (4 + α)) ≤
        C * (1 + B) * ε ^ (4 + α) := by
      rw [Real.mul_rpow hA hε.le]
      calc
        _ = (((2 : ℝ) ^ (12 : ℕ) * A ^ (4 + α)) * B) * ε ^ (4 + α) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul (le_max_right _ _) (by linarith only []) hB hC.le)
          (Real.rpow_nonneg hε.le _)
    have hD : 0 ≤ C * (1 + B) * ε ^ (4 + α) := by positivity
    refine ⟨hD, hD, fun x hx => (hHigh x hx).trans hCap, fun x hx y hy => ?_⟩
    exact (hInc y hy x hx).trans (mul_le_mul_of_nonneg_right hCap (Real.rpow_nonneg (abs_nonneg _) _))

end DropFormation.Manuscript.S05.Theorem02InductionBounds
