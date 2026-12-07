import DropFormation.Manuscript.S04.Prop02Variation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.Constructions

/-!
The maximum estimate for the four weighted inverse-chart jets in the
signed branches of Proposition 8.1. Variation of constants on each row
retains the sign of the dilation term. Taking the maximum gives the
integral comparison for the same scalar rate as in the Dini inequality.
-/

open MeasureTheory Set
open scoped BigOperators

namespace DropFormation.Manuscript.S08.BootstrapSignedMaxGronwall

/-- The maximum absolute value of the four weighted chart derivatives. -/
noncomputable def maxJet (V : Fin 4 → ℝ → ℝ) (t : ℝ) : ℝ :=
  ‖fun k => V k t‖

theorem abs_le_maxJet (V : Fin 4 → ℝ → ℝ) (k : Fin 4) (t : ℝ) :
    |V k t| ≤ maxJet V t := by
  simpa only [maxJet, Real.norm_eq_abs] using norm_le_pi_norm (fun j => V j t) k

theorem maxJet_le_iff {V : Fin 4 → ℝ → ℝ} {t B : ℝ} :
    maxJet V t ≤ B ↔ ∀ k, |V k t| ≤ B := by
  simpa only [maxJet, Real.norm_eq_abs] using
    (pi_norm_le_iff_of_nonempty (f := fun j => V j t) (r := B))

/-- At a core entry the weight of each of the four jets is less than two.
Index zero here is the first chart derivative, with weight one. -/
theorem core_entry_weight_lt_two {Λc : ℝ} (hΛ₀ : 0 ≤ Λc) (hΛ₁ : Λc ≤ 1 / 16)
    (k : Fin 4) : (Real.sqrt (1 + Λc ^ 2)) ^ (k : ℕ) < 2 := by
  have hSq : Λc ^ 2 ≤ (1 / 16 : ℝ) ^ 2 := pow_le_pow_left₀ hΛ₀ hΛ₁ 2
  have hh : Real.sqrt (1 + Λc ^ 2) ≤ 5 / 4 := by
    calc
      _ ≤ Real.sqrt ((5 / 4 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith only [hSq])
      _ = 5 / 4 := Real.sqrt_sq (by norm_num)
  calc
    _ ≤ (5 / 4 : ℝ) ^ (k : ℕ) := pow_le_pow_left₀ (Real.sqrt_nonneg _) hh _
    _ ≤ (5 / 4 : ℝ) ^ (3 : ℕ) := pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ k.isLt)
    _ < 2 := by norm_num

private theorem abs_le_variation_of_nonneg_zero {v d source : ℝ → ℝ} {b : ℝ}
    (hb : 0 ≤ b) (hv : ContinuousOn v (Icc 0 b)) (hd : ContinuousOn d (Icc 0 b))
    (hs : ContinuousOn source (Icc 0 b))
    (hODE : ∀ t ∈ Ioo (0 : ℝ) b, HasDerivAt v (-d t * v t + source t) t)
    (hDamp : ∀ t ∈ Icc (0 : ℝ) b, 0 ≤ d t) :
    |v b| ≤ |v 0| + ∫ t in (0 : ℝ)..b, |source t| := by
  let E (t : ℝ) := Real.exp (-(∫ r in t..b, d r))
  have hEc : ContinuousOn E (Icc 0 b) := by
    rw [← uIcc_of_le hb]
    exact Real.continuous_exp.comp_continuousOn
      (intervalIntegral.continuousOn_primitive_interval_left
        (show IntegrableOn d (uIcc 0 b) by rw [uIcc_of_le hb]; exact hd.integrableOn_Icc)).neg
  have hE₀ (t : ℝ) : 0 ≤ E t := Real.exp_nonneg _
  have hE (t : ℝ) (ht : t ∈ Icc (0 : ℝ) b) : E t ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    exact neg_nonpos.mpr (intervalIntegral.integral_nonneg ht.2
      fun r hr => hDamp r ⟨ht.1.trans hr.1, hr.2⟩)
  have hEq := S04.Prop02Variation.variation_of_constants hb hv hd hs hODE
  change v b = E 0 * v 0 + ∫ t in 0..b, E t * source t at hEq
  rw [hEq]
  calc
    _ ≤ |E 0 * v 0| + |∫ t in (0 : ℝ)..b, E t * source t| := abs_add_le _ _
    _ ≤ |v 0| + ∫ t in (0 : ℝ)..b, |source t| := by
      apply add_le_add
      · rw [abs_mul, abs_of_nonneg (hE₀ 0)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hE 0 ⟨le_rfl, hb⟩)
      · refine (intervalIntegral.abs_integral_le_integral_abs hb).trans ?_
        apply intervalIntegral.integral_mono_on hb
          ((hEc.mul hs).abs.intervalIntegrable_of_Icc hb) (hs.abs.intervalIntegrable_of_Icc hb)
        intro t ht
        change |E t * source t| ≤ |source t|
        rw [abs_mul, abs_of_nonneg (hE₀ t)]
        exact mul_le_of_le_one_left (abs_nonneg _) (hE t ht)

private theorem abs_le_variation_of_nonneg {v d source : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hv : ContinuousOn v (Icc a b)) (hd : ContinuousOn d (Icc a b))
    (hs : ContinuousOn source (Icc a b))
    (hODE : ∀ t ∈ Ioo a b, HasDerivAt v (-d t * v t + source t) t)
    (hDamp : ∀ t ∈ Icc a b, 0 ≤ d t) :
    |v b| ≤ |v a| + ∫ t in a..b, |source t| := by
  let shift (t : ℝ) := t + a
  have hShift : MapsTo shift (Icc 0 (b - a)) (Icc a b) := by
    intro t ht
    exact ⟨by dsimp [shift]; linarith only [ht.1], by dsimp [shift]; linarith only [ht.2]⟩
  have hShiftC : Continuous shift := continuous_id.add continuous_const
  have hShiftD (t : ℝ) : HasDerivAt shift 1 t := (hasDerivAt_id t).add_const a
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) (b - a)) :
      HasDerivAt (fun s => v (shift s)) (-d (shift t) * v (shift t) + source (shift t)) t := by
    have ht' : shift t ∈ Ioo a b :=
      ⟨by dsimp [shift]; linarith only [ht.1], by dsimp [shift]; linarith only [ht.2]⟩
    simpa only [Function.comp_def, one_smul] using (hODE (shift t) ht').scomp t (hShiftD t)
  have h := abs_le_variation_of_nonneg_zero (sub_nonneg.mpr hab)
    (hv.comp hShiftC.continuousOn hShift) (hd.comp hShiftC.continuousOn hShift)
    (hs.comp hShiftC.continuousOn hShift) hD (fun t ht => hDamp (shift t) (hShift ht))
  have hIntegral : (∫ t in (0 : ℝ)..(b - a), |source (t + a)|) =
      ∫ t in a..b, |source t| := by
    simpa only [zero_add, sub_add_cancel] using
      intervalIntegral.integral_comp_add_right (a := 0) (b := b - a) (fun t => |source t|) a
  simpa only [shift, Function.comp_apply, zero_add, sub_add_cancel, hIntegral] using h

private theorem hasDerivAt_primitive_on_Ioo {f : ℝ → ℝ} {a b t : ℝ}
    (hf : ContinuousOn f (Icc a b)) (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => ∫ u in a..s, f u) (f t) t := by
  exact intervalIntegral.integral_hasDerivAt_right
    ((hf.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    (ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioo
      (hf.mono Ioo_subset_Icc_self) t ht)
    (hf.continuousAt (Icc_mem_nhds ht.1 ht.2))

private theorem gronwall_of_integral_comparison {N R : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hN : ContinuousOn N (Icc a b)) (hR : ContinuousOn R (Icc a b))
    (hR₀ : ∀ t ∈ Icc a b, 0 ≤ R t)
    (hComparison : ∀ t ∈ Icc a b, N t ≤ N a + ∫ u in a..t, R u * N u) :
    N b ≤ Real.exp (∫ t in a..b, R t) * N a := by
  let A (t : ℝ) := ∫ u in a..t, R u
  let P (t : ℝ) := N a + ∫ u in a..t, R u * N u
  let Z (t : ℝ) := Real.exp (-A t) * P t
  have hPrimitive {f : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) :
      ContinuousOn (fun t => ∫ u in a..t, f u) (Icc a b) := by
    rw [← uIcc_of_le hab]
    exact intervalIntegral.continuousOn_primitive_interval
      (show IntegrableOn f (uIcc a b) by rw [uIcc_of_le hab]; exact hf.integrableOn_Icc)
  have hZC : ContinuousOn Z (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn (hPrimitive hR).neg).mul
      (continuousOn_const.add (hPrimitive (hR.mul hN)))
  have hZD (t : ℝ) (ht : t ∈ Ioo a b) :
      HasDerivAt Z (Real.exp (-A t) * (R t * (N t - P t))) t := by
    have hDA : HasDerivAt A (R t) t := hasDerivAt_primitive_on_Ioo hR ht
    have hDP : HasDerivAt P (R t * N t) t :=
      (hasDerivAt_primitive_on_Ioo (hR.mul hN) ht).const_add (N a)
    refine (hDA.neg.exp.mul hDP).congr_deriv ?_
    change Real.exp (-A t) * (-R t) * P t + Real.exp (-A t) * (R t * N t) = _
    ring
  have hZanti : AntitoneOn Z (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b) hZC
    · rw [interior_Icc]
      exact fun t ht => (hZD t ht).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro t ht
      rw [(hZD t ht).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _)
        (mul_nonpos_of_nonneg_of_nonpos (hR₀ t (Ioo_subset_Icc_self ht))
          (sub_nonpos.mpr (hComparison t (Ioo_subset_Icc_self ht))))
  have hPa : Z a = N a := by
    simp only [Z, P, A, intervalIntegral.integral_same, add_zero, neg_zero, Real.exp_zero, one_mul]
  have hZb : Z b ≤ N a := (hZanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab).trans_eq hPa
  calc
    N b ≤ P b := hComparison b ⟨hab, le_rfl⟩
    _ = Real.exp (A b) * Z b := by
      rw [show Z b = Real.exp (-A b) * P b from rfl, ← mul_assoc, ← Real.exp_add,
        add_neg_cancel, Real.exp_zero, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hZb (Real.exp_nonneg _)

/-- The simultaneous maximum estimate for the four rows of the differentiated
inverse chart. The nonpositive diagonal rate is separated from the absolute
row sum of the other coefficients. -/
theorem maxJet_le_exp_integral {a b : ℝ} {V damp : Fin 4 → ℝ → ℝ}
    {coeff : Fin 4 → Fin 4 → ℝ → ℝ} {R : ℝ → ℝ}
    (hab : a ≤ b) (hV : ∀ k, ContinuousOn (V k) (Icc a b))
    (hD : ∀ k, ContinuousOn (damp k) (Icc a b))
    (hC : ∀ k j, ContinuousOn (coeff k j) (Icc a b))
    (hR : ContinuousOn R (Icc a b)) (hR₀ : ∀ t ∈ Icc a b, 0 ≤ R t)
    (hODE : ∀ k t, t ∈ Ioo a b →
      HasDerivAt (V k) (damp k t * V k t + ∑ j, coeff k j t * V j t) t)
    (hDamp : ∀ k t, t ∈ Icc a b → damp k t ≤ 0)
    (hRow : ∀ k t, t ∈ Icc a b → (∑ j, |coeff k j t|) ≤ R t) :
    maxJet V b ≤ Real.exp (∫ t in a..b, R t) * maxJet V a := by
  let N := maxJet V
  let F (k : Fin 4) (t : ℝ) := ∑ j, coeff k j t * V j t
  have hVC : ContinuousOn (fun t k => V k t) (Icc a b) := continuousOn_pi.2 hV
  have hN : ContinuousOn N (Icc a b) := hVC.norm
  have hFC (k : Fin 4) : ContinuousOn (F k) (Icc a b) :=
    continuousOn_finsetSum Finset.univ fun j _ => (hC k j).mul (hV j)
  have hFR (k : Fin 4) (t : ℝ) (ht : t ∈ Icc a b) : |F k t| ≤ R t * N t := by
    calc
      |F k t| ≤ ∑ j, |coeff k j t * V j t| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |coeff k j t| * N t := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (abs_le_maxJet V j t) (abs_nonneg _)
      _ = (∑ j, |coeff k j t|) * N t := by rw [Finset.sum_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hRow k t ht) (norm_nonneg _)
  refine gronwall_of_integral_comparison hab hN hR hR₀ fun t ht => ?_
  apply maxJet_le_iff.mpr
  intro k
  have hSub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
  have hRowIntegral : |V k t| ≤ |V k a| + ∫ u in a..t, |F k u| := by
    refine abs_le_variation_of_nonneg (d := fun u => -damp k u) ht.1 ((hV k).mono hSub)
      ((hD k).neg.mono hSub) ((hFC k).mono hSub) ?_ ?_
    · intro u hu
      simpa only [neg_neg, F] using hODE k u ⟨hu.1, hu.2.trans_le ht.2⟩
    · exact fun u hu => neg_nonneg.mpr (hDamp k u (hSub hu))
  apply hRowIntegral.trans
  refine add_le_add (abs_le_maxJet V k a) (intervalIntegral.integral_mono_on ht.1
    (((hFC k).abs.mono hSub).intervalIntegrable_of_Icc ht.1)
    (((hR.mul hN).mono hSub).intervalIntegrable_of_Icc ht.1) ?_)
  exact fun u hu => hFR k u (hSub hu)

/-- The time-dependent absolute row-sum rate for the signed branch. -/
noncomputable def signedRate (C_f : ℝ) (p M₁ D_W : ℝ → ℝ) (t : ℝ) : ℝ :=
  C_f * |p t| + (|M₁ t| + 20 * D_W t)

/-- On the segment following initial time or the last core crossing, every
weighted signed jet is bounded by the incoming bound times the prescribed
exponential factor. -/
theorem abs_weighted_jet_le_of_signed_budget {a b C_f N₀ : ℝ}
    {V damp : Fin 4 → ℝ → ℝ} {coeff : Fin 4 → Fin 4 → ℝ → ℝ}
    {p M₁ D_W : ℝ → ℝ}
    (hab : a ≤ b) (hCf : 0 ≤ C_f)
    (hV : ∀ k, ContinuousOn (V k) (Icc a b))
    (hD : ∀ k, ContinuousOn (damp k) (Icc a b))
    (hC : ∀ k j, ContinuousOn (coeff k j) (Icc a b))
    (hp : ContinuousOn p (Icc a b)) (hM : ContinuousOn M₁ (Icc a b))
    (hW : ContinuousOn D_W (Icc a b)) (hW₀ : ∀ t ∈ Icc a b, 0 ≤ D_W t)
    (hODE : ∀ k t, t ∈ Ioo a b →
      HasDerivAt (V k) (damp k t * V k t + ∑ j, coeff k j t * V j t) t)
    (hDamp : ∀ k t, t ∈ Icc a b → damp k t ≤ 0)
    (hRow : ∀ k t, t ∈ Icc a b → (∑ j, |coeff k j t|) ≤ signedRate C_f p M₁ D_W t)
    (hP : (∫ t in a..b, |p t|) ≤ 3 / 20)
    (hErr : (∫ t in a..b, |M₁ t| + 20 * D_W t) ≤ 1)
    (hInit : ∀ k, |V k a| ≤ N₀) (k : Fin 4) :
    |V k b| ≤ Real.exp (3 * C_f / 20 + 1) * N₀ := by
  have hPC : ContinuousOn (fun t => C_f * |p t|) (Icc a b) := continuousOn_const.mul hp.abs
  have hEC : ContinuousOn (fun t => |M₁ t| + 20 * D_W t) (Icc a b) :=
    hM.abs.add (continuousOn_const.mul hW)
  have hRC : ContinuousOn (signedRate C_f p M₁ D_W) (Icc a b) := hPC.add hEC
  have hR₀ (t : ℝ) (ht : t ∈ Icc a b) : 0 ≤ signedRate C_f p M₁ D_W t := by
    unfold signedRate
    exact add_nonneg (mul_nonneg hCf (abs_nonneg _))
      (add_nonneg (abs_nonneg _) (mul_nonneg (by norm_num) (hW₀ t ht)))
  have hBudget : (∫ t in a..b, signedRate C_f p M₁ D_W t) ≤ 3 * C_f / 20 + 1 := by
    change (∫ t in a..b, C_f * |p t| + (|M₁ t| + 20 * D_W t)) ≤ _
    rw [intervalIntegral.integral_add (hPC.intervalIntegrable_of_Icc hab)
      (hEC.intervalIntegrable_of_Icc hab), intervalIntegral.integral_const_mul]
    have h := add_le_add (mul_le_mul_of_nonneg_left hP hCf) hErr
    exact h.trans_eq (by ring)
  have hNa : maxJet V a ≤ N₀ := maxJet_le_iff.mpr hInit
  calc
    |V k b| ≤ maxJet V b := abs_le_maxJet V k b
    _ ≤ Real.exp (∫ t in a..b, signedRate C_f p M₁ D_W t) * maxJet V a :=
      maxJet_le_exp_integral hab hV hD hC hRC hR₀ hODE hDamp hRow
    _ ≤ Real.exp (3 * C_f / 20 + 1) * maxJet V a :=
      mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hBudget) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hNa (Real.exp_nonneg _)

end DropFormation.Manuscript.S08.BootstrapSignedMaxGronwall
