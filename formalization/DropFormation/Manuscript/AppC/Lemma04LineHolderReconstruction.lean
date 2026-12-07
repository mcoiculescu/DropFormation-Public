import DropFormation.Manuscript.AppC.Lemma04LineBernstein
import DropFormation.Manuscript.AppC.Lemma04LineReconstruction
import DropFormation.Manuscript.S07.Lemma03RealLineSynthesis

/-!
# Bounded Hölder regularity from dyadic bounds on tempered distributions

The enlarged cutoff reproduces each block as a smooth convolution.
Bernstein's estimate and the geometric summation then give a bounded
Hölder representative of the original tempered distribution.
-/

open MeasureTheory Filter
open scoped BigOperators ContDiff ENNReal FourierTransform SchwartzMap Topology

namespace DropFormation.Manuscript.AppC.Lemma04LineHolderReconstruction

open Lemma04DyadicMultiplier Lemma04LineBernstein Lemma04LineReconstruction
open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.S07.Lemma03RealLineSynthesis
open DropFormation.Manuscript.S07.Lemma03DyadicCutoff

noncomputable section

private theorem scale_pos (n : ℕ) : 0 < (2 : ℝ) ^ n := by positivity

/-- The enlarged low or high cutoff at each index of the line partition. -/
def lineDyadicEnlargedCutoff : ℕ → 𝓢(ℝ, ℂ)
  | 0 => lineEnlargedLowCutoff
  | j + 1 => lineEnlargedHighCutoff ((2 : ℝ) ^ j) (scale_pos j)

theorem lineDyadicCutoff_mul_enlarged (n : ℕ) :
    (lineDyadicCutoff n : ℝ → ℂ) * (lineDyadicEnlargedCutoff n : ℝ → ℂ) =
      (lineDyadicCutoff n : ℝ → ℂ) := by
  funext ξ
  cases n with
  | zero =>
      change (low (ξ / 1) : ℂ) * (low (ξ / 2) : ℂ) = (low (ξ / 1) : ℂ)
      simpa only [div_one, Pi.one_apply, mul_one, one_mul, mul_comm] using
        (low_block_enlargement_product (1 : ℝ → ℂ) ξ)
  | succ j =>
      change (high (ξ / (2 : ℝ) ^ j) : ℂ) * (enlarged (ξ / (2 : ℝ) ^ j) : ℂ) =
        (high (ξ / (2 : ℝ) ^ j) : ℂ)
      simpa only [Pi.one_apply, mul_one, one_mul, mul_comm] using
        (high_block_enlargement_product (1 : ℝ → ℂ) ((2 : ℝ) ^ j) ξ)

/-- A block of any tempered distribution is fixed by its enlarged cutoff. -/
theorem lineMultiplier_enlarged_fixes_block (n : ℕ) (U : 𝓢'(ℝ, ℂ)) :
    lineMultiplier (lineDyadicEnlargedCutoff n) (lineMultiplier (lineDyadicCutoff n) U) =
      lineMultiplier (lineDyadicCutoff n) U := by
  rw [lineMultiplier_compose (lineDyadicCutoff n).hasTemperateGrowth
    (lineDyadicEnlargedCutoff n).hasTemperateGrowth, lineDyadicCutoff_mul_enlarged]

/-- Uniform derivative estimates for the enlarged smooth representatives. -/
theorem exists_norm_iteratedDeriv_lineDyadicEnlarged_le (k : ℕ) :
    ∃ C > 0, ∀ (n j : ℕ), j ≤ k → ∀ (g : LInf) (x : ℝ),
      ‖iteratedDeriv j (smoothKernelRep (lineDyadicEnlargedCutoff n) g) x‖ ≤
        C * ((2 : ℝ) ^ n) ^ j * ‖g‖ := by
  let A (j : ℕ) := ∫ y : ℝ, ‖kernelJet (𝓕⁻ lineEnlargedLowCutoff) j y‖
  let B (j : ℕ) := ∫ y : ℝ, ‖kernelJet (𝓕⁻ (lineEnlargedHighCutoff 1 one_pos)) j y‖
  let C : ℝ := 1 + ∑ j ∈ Finset.range (k + 1), (A j + B j)
  have hA (j : ℕ) : 0 ≤ A j := integral_nonneg (fun _ => norm_nonneg _)
  have hB (j : ℕ) : 0 ≤ B j := integral_nonneg (fun _ => norm_nonneg _)
  have hC : 0 < C := by
    dsimp only [C]
    exact add_pos_of_pos_of_nonneg one_pos
      (Finset.sum_nonneg fun j _ => add_nonneg (hA j) (hB j))
  refine ⟨C, hC, fun n j hj g x => ?_⟩
  have hAB : A j + B j ≤ C := by
    have h := Finset.single_le_sum (f := fun j => A j + B j)
      (fun i _ => add_nonneg (hA i) (hB i)) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    exact h.trans (le_add_of_nonneg_left zero_le_one)
  have hAC : A j ≤ C := (le_add_of_nonneg_right (hB j)).trans hAB
  have hBC : B j ≤ C := (le_add_of_nonneg_left (hA j)).trans hAB
  cases n with
  | zero =>
      rw [pow_zero, one_pow, mul_one]
      exact (norm_iteratedDeriv_enlargedLowRep_le g j x).trans
        (mul_le_mul_of_nonneg_right hAC (norm_nonneg _))
  | succ n =>
      have hN : (2 : ℝ) ^ n ≤ 2 ^ (n + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) (by norm_num)
      calc
        _ ≤ ((2 : ℝ) ^ n) ^ j * B j * ‖g‖ :=
          norm_iteratedDeriv_enlargedHighRep_le g (scale_pos n) j x
        _ = B j * ((2 : ℝ) ^ n) ^ j * ‖g‖ := by rw [mul_comm (B j)]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul hBC (pow_le_pow_left₀ (by positivity) hN _) (by positivity) hC.le)
          (norm_nonneg _)

/-- A tempered distribution with classical scaled dyadic bounds has a
bounded Hölder representative of the indicated noninteger order. -/
theorem exists_holder_rep_of_scaled_lineDyadic_bounds {α : ℝ} {k : ℕ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ {B : ℝ}, 0 ≤ B → ∀ (U : 𝓢'(ℝ, ℂ)) (g : ℕ → LInf),
      (∀ n, lineMultiplier (lineDyadicCutoff n) U = Lp.toTemperedDistribution (g n)) →
      (∀ n, ‖g n‖ ≤ B * ((2 : ℝ) ^ n) ^ (-((k : ℝ) + α))) →
      ∃ u : ℝ → ℂ, ∃ hmem : MemLp u ∞ volume,
        Lp.toTemperedDistribution (hmem.toLp u) = U ∧ ContDiff ℝ k u ∧
        (∀ j ≤ k, ∀ x, ‖iteratedDeriv j u x‖ ≤ C * B) ∧
          ∀ x y : ℝ, ‖iteratedDeriv k u x - iteratedDeriv k u y‖ ≤ C * B * |x - y| ^ α := by
  obtain ⟨C₀, hC₀, hDeriv⟩ := exists_norm_iteratedDeriv_lineDyadicEnlarged_le (k + 1)
  let q : ℝ := (2 : ℝ) ^ (-α)
  let G : ℝ := (1 - q)⁻¹
  let H : ℝ := ((2 : ℝ) ^ (1 - α)) / ((2 : ℝ) ^ (1 - α) - 1) + G
  let C : ℝ := 1 + (2 * C₀) * (G + H)
  have hq₀ : 0 ≤ q := Real.rpow_nonneg (by norm_num) _
  have hq₁ : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hα)
  have hG : 0 ≤ G := inv_nonneg.mpr (sub_nonneg.mpr hq₁.le)
  have hr : 1 < (2 : ℝ) ^ (1 - α) := Real.one_lt_rpow (by norm_num) (sub_pos.mpr hα₁)
  have hH : 0 ≤ H := add_nonneg (div_nonneg (zero_le_one.trans hr.le)
    (sub_nonneg.mpr hr.le)) hG
  have hC : 0 < C := add_pos_of_pos_of_nonneg one_pos
    (mul_nonneg (mul_nonneg zero_le_two hC₀.le) (add_nonneg hG hH))
  refine ⟨C, hC, fun {B} hB U g hBlock hNorm => ?_⟩
  let u (n : ℕ) : ℝ → ℂ := smoothKernelRep (lineDyadicEnlargedCutoff n) (g n)
  let D : ℝ := C₀ * B
  have hD : 0 ≤ D := mul_nonneg hC₀.le hB
  have hq (n : ℕ) : ((2 : ℝ) ^ n) ^ (-α) = q ^ n := by
    dsimp only [q]
    rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2), mul_comm (n : ℝ),
      Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  have hsmooth (n : ℕ) : ContDiff ℝ ∞ (u n) :=
    contDiff_convolve_schwartz _ _
  have hRep (n : ℕ) : (g n : ℝ → ℂ) =ᵐ[volume] u n := by
    apply ae_eq_smoothKernelRep_of_lineMultiplier_fixed
    rw [← hBlock n, lineMultiplier_enlarged_fixes_block]
  have hraw (j : ℕ) (hj : j ≤ k + 1) (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv j (u n) x‖ ≤ D * ((2 : ℝ) ^ n) ^ ((j : ℝ) - ((k : ℝ) + α)) := by
    have hN := scale_pos n
    calc
      _ ≤ C₀ * ((2 : ℝ) ^ n) ^ j * ‖g n‖ := hDeriv n j hj (g n) x
      _ ≤ C₀ * ((2 : ℝ) ^ n) ^ j * (B * ((2 : ℝ) ^ n) ^ (-((k : ℝ) + α))) :=
        mul_le_mul_of_nonneg_left (hNorm n) (mul_nonneg hC₀.le (pow_nonneg hN.le _))
      _ = D * (((2 : ℝ) ^ n) ^ j * ((2 : ℝ) ^ n) ^ (-((k : ℝ) + α))) := by
        dsimp only [D]
        ac_rfl
      _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_add hN, sub_eq_add_neg]
  have hjet (j : ℕ) (hj : j ≤ k) (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv j (u n) x‖ ≤ D * q ^ n := by
    rw [← hq n]
    have hN : 1 ≤ (2 : ℝ) ^ n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have he : (j : ℝ) - ((k : ℝ) + α) ≤ -α := by
      have h : (j : ℝ) ≤ k := by exact_mod_cast hj
      linarith
    exact (hraw j (Nat.le_succ_of_le hj) n x).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN he) hD)
  have hslope (n : ℕ) (x : ℝ) :
      ‖deriv (iteratedDeriv k (u n)) x‖ ≤ (D * q ^ n) * (2 : ℝ) ^ n := by
    rw [← iteratedDeriv_succ]
    apply (hraw (k + 1) le_rfl n x).trans
    have he : ((k + 1 : ℕ) : ℝ) - ((k : ℝ) + α) = -α + 1 := by push_cast; ring
    rw [he, Real.rpow_add (scale_pos n), hq n, Real.rpow_one]
    exact le_of_eq (mul_assoc D (q ^ n) ((2 : ℝ) ^ n)).symm
  have hinc (n : ℕ) (x y : ℝ) :
      ‖iteratedDeriv k (u n) x - iteratedDeriv k (u n) y‖ ≤
        (2 * D) * (q ^ n * min 1 ((2 : ℝ) ^ n * |x - y|)) := by
    have hdiff : Differentiable ℝ (iteratedDeriv k (u n)) :=
      (hsmooth n).differentiable_iteratedDeriv k
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top k))
    simpa only [mul_assoc] using
      norm_sub_le_dyadic_of_jet_and_slope (mul_nonneg hD (pow_nonneg hq₀ n))
        (scale_pos n).le hdiff (hjet k le_rfl n) (hslope n) x y
  have hjets (j : ℕ) (hj : j ≤ k) (n : ℕ) (x : ℝ) :
      ‖iteratedDeriv j (u n) x‖ ≤ (2 * D) * q ^ n :=
    (hjet j hj n x).trans
      (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hq₀ n))
  have hs : Summable (fun n : ℕ => D * q ^ n) :=
    (summable_geometric_of_lt_one hq₀ hq₁).mul_left D
  obtain ⟨hmem, hU⟩ := exists_memLp_tsum_eq_lineDyadic_reconstruction U g u
    (fun n => (hsmooth n).continuous) hs
    (fun n x => by simpa only [iteratedDeriv_zero] using hjet 0 (Nat.zero_le _) n x)
    hRep hBlock
  obtain ⟨hcont, hsup, hHol⟩ :=
    holder_tsum_of_dyadic_jets hα hα₁ (by positivity : 0 ≤ 2 * D) u
      (fun n => (hsmooth n).of_le
        (WithTop.coe_le_coe.mpr (ENat.natCast_lt_top k).le)) hjets hinc
  have hMain : (2 * D) * (G + H) ≤ C * B := by
    calc
      _ = ((2 * C₀) * (G + H)) * B := by dsimp only [D]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hB
  refine ⟨_, hmem, hU, hcont, ?_, ?_⟩
  · intro j hj x
    exact (hsup j hj x).trans
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH) (by positivity : 0 ≤ 2 * D)).trans hMain)
  · intro x y
    exact (hHol x y).trans (mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hG) (by positivity : 0 ≤ 2 * D)).trans hMain)
      (Real.rpow_nonneg (abs_nonneg _) _))

end

end DropFormation.Manuscript.AppC.Lemma04LineHolderReconstruction
