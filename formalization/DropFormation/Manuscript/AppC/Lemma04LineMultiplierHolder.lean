import DropFormation.Manuscript.AppC.Lemma04LineHolderReconstruction

/-!
# A Hölder estimate from scaled L¹ bounds on multiplier kernels

The enlarged cutoff gives the multiplier action on each block. Young's
inequality converts its kernel bound and the input dyadic estimate into
the scaled output estimate used in distributional reconstruction.
-/

open MeasureTheory
open scoped ContDiff ENNReal FourierTransform SchwartzMap

namespace DropFormation.Manuscript.AppC.Lemma04LineMultiplierHolder

open Lemma04DyadicMultiplier Lemma04LineReconstruction Lemma04LineHolderReconstruction
open DropFormation.Manuscript.AppD.Lemma01Convolution

noncomputable section

private theorem inverseSchwartz_integrable (q : 𝓢(ℝ, ℂ)) :
    Integrable (𝓕⁻ (q : ℝ → ℂ)) := by
  rw [← SchwartzMap.fourierInv_coe]
  exact (𝓕⁻ q).integrable

/-- The inverse Schwartz multiplier acting on the bounded function class. -/
def convolveSchwartzInverse (q : 𝓢(ℝ, ℂ)) : LInf →L[ℂ] LInf :=
  convolveLInf (𝓕⁻ (q : ℝ → ℂ)) (inverseSchwartz_integrable q)

theorem norm_convolveSchwartzInverse_apply_le (q : 𝓢(ℝ, ℂ)) (f : LInf) :
    ‖convolveSchwartzInverse q f‖ ≤ (∫ x : ℝ, ‖(𝓕⁻ q) x‖) * ‖f‖ := by
  have h := (convolveSchwartzInverse q).le_opNorm f
  apply h.trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa only [convolveSchwartzInverse, SchwartzMap.fourierInv_coe] using
    norm_convolveLInf_le (𝓕⁻ (q : ℝ → ℂ)) (inverseSchwartz_integrable q)

private theorem lineMultiplier_block_represented {m : ℝ → ℂ}
    (hm : m.HasTemperateGrowth) (n : ℕ) (f : LInf) :
    lineMultiplier (lineDyadicCutoff n) (lineMultiplier m (Lp.toTemperedDistribution f)) =
      Lp.toTemperedDistribution
        (convolveSchwartzInverse (SchwartzMap.smulLeftCLM ℂ m (lineDyadicEnlargedCutoff n))
          (convolveSchwartzInverse (lineDyadicCutoff n) f)) := by
  refine lineMultiplier_block_eq_enlarged_convolution hm (lineDyadicCutoff n)
    (SchwartzMap.smulLeftCLM ℂ m (lineDyadicEnlargedCutoff n)) ?_ f
  intro ξ
  have h := congrFun (lineDyadicCutoff_mul_enlarged n) ξ
  change lineDyadicCutoff n ξ * lineDyadicEnlargedCutoff n ξ = lineDyadicCutoff n ξ at h
  rw [SchwartzMap.smulLeftCLM_apply_apply hm, smul_eq_mul, mul_assoc,
    mul_comm (lineDyadicEnlargedCutoff n ξ), h]

/-- A line symbol whose enlarged kernels grow like scale to the power r
has the corresponding bounded Hölder mapping property. -/
theorem exists_holder_rep_lineMultiplier_of_scaled_kernel {α r : ℝ} {k : ℕ}
    (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C > 0, ∀ {m : ℝ → ℂ}, m.HasTemperateGrowth →
      ∀ {A B : ℝ}, 0 ≤ A → 0 ≤ B → ∀ f : LInf,
      (∀ n, (∫ x : ℝ, ‖(𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m
          (lineDyadicEnlargedCutoff n))) x‖) ≤ A * ((2 : ℝ) ^ n) ^ r) →
      (∀ n, ‖convolveSchwartzInverse (lineDyadicCutoff n) f‖ ≤
        B * ((2 : ℝ) ^ n) ^ (-((k : ℝ) + r + α))) →
      ∃ u : ℝ → ℂ, ∃ hmem : MemLp u ∞ volume,
        Lp.toTemperedDistribution (hmem.toLp u) = lineMultiplier m (Lp.toTemperedDistribution f) ∧
          ContDiff ℝ k u ∧ (∀ j ≤ k, ∀ x, ‖iteratedDeriv j u x‖ ≤ C * (A * B)) ∧
          ∀ x y : ℝ, ‖iteratedDeriv k u x - iteratedDeriv k u y‖ ≤
            C * (A * B) * |x - y| ^ α := by
  obtain ⟨C, hC, hrec⟩ := exists_holder_rep_of_scaled_lineDyadic_bounds (k := k) hα hα₁
  refine ⟨C, hC, fun {m} hm {A B} hA hB f hkernel hinput => ?_⟩
  let U := lineMultiplier m (Lp.toTemperedDistribution f)
  let g (n : ℕ) := convolveSchwartzInverse
    (SchwartzMap.smulLeftCLM ℂ m (lineDyadicEnlargedCutoff n))
    (convolveSchwartzInverse (lineDyadicCutoff n) f)
  have hblocks (n : ℕ) : lineMultiplier (lineDyadicCutoff n) U =
      Lp.toTemperedDistribution (g n) :=
    lineMultiplier_block_represented hm n f
  apply hrec (mul_nonneg hA hB) U g hblocks
  intro n
  let N : ℝ := (2 : ℝ) ^ n
  have hN : 0 < N := by dsimp [N]; positivity
  have hkr : 0 ≤ A * N ^ r := mul_nonneg hA (Real.rpow_nonneg hN.le _)
  calc
    ‖g n‖ ≤ (∫ x : ℝ, ‖(𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m
          (lineDyadicEnlargedCutoff n))) x‖) *
          ‖convolveSchwartzInverse (lineDyadicCutoff n) f‖ :=
      norm_convolveSchwartzInverse_apply_le _ _
    _ ≤ (A * N ^ r) * (B * N ^ (-((k : ℝ) + r + α))) :=
      mul_le_mul (hkernel n) (hinput n) (norm_nonneg _) hkr
    _ = (A * B) * (N ^ r * N ^ (-((k : ℝ) + r + α))) := by ac_rfl
    _ = _ := by
      change (A * B) * (N ^ r * N ^ (-((k : ℝ) + r + α))) =
        (A * B) * N ^ (-((k : ℝ) + α))
      rw [← Real.rpow_add hN]
      congr 2
      ring

end

end DropFormation.Manuscript.AppC.Lemma04LineMultiplierHolder
