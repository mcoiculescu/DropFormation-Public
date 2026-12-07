import DropFormation.Manuscript.AppE.Lemma01PairCompactKernelPairing

/-!
# Joint continuity of the frozen convolution

The compactness argument for Lemma E.1 gives a globally bounded profile
with locally bounded second spatial derivative. An enlarged rectangle
controls the symmetric increment for small displacements. The global
profile bound controls the tail.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairFrozenSpacetimeContinuity

open Filter MeasureTheory Set
open scoped Topology
open Lemma01PairCompactKernelPairing Lemma01PairKernelLimit Lemma01PairKernelSymbol
open Lemma01PairKernelWeakTest

/-- The exact frozen convolution is jointly continuous in time and position,
and its kernel integrand is integrable at every point. -/
theorem continuous_integrable_frozenConvolution_spacetime {θ B R : ℝ} {r : ℝ → ℝ}
    {v v₁ v₂ : ℝ × ℝ → ℂ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2))
    (hr : Continuous r) (hrB : ∀ t, |r t| ≤ R)
    (hv : Continuous v) (hv₂ : Continuous v₂) (hvB : ∀ p, ‖v p‖ ≤ B)
    (hD₁ : ∀ t x, HasDerivAt (fun y => v (t, y)) (v₁ (t, x)) x)
    (hD₂ : ∀ t x, HasDerivAt (fun y => v₁ (t, y)) (v₂ (t, x)) x) :
    Continuous (fun p : ℝ × ℝ => frozenConvolution θ (r p.1) (fun x => v (p.1, x)) p.2) ∧
      ∀ p : ℝ × ℝ, Integrable (fun w => (angularKernel θ w : ℂ) *
        symmetricIncrement (fun x => v (p.1, x)) (r p.1 * w) p.2) := by
  let F (p : ℝ × ℝ) (w : ℝ) :=
    (angularKernel θ w : ℂ) * symmetricIncrement (fun x => v (p.1, x)) (r p.1 * w) p.2
  have hW (p : ℝ × ℝ) : Continuous
      (fun w => symmetricIncrement (fun x => v (p.1, x)) (r p.1 * w) p.2) := by
    unfold symmetricIncrement
    fun_prop
  have hP (w : ℝ) : Continuous (fun p => F p w) := by
    unfold F symmetricIncrement
    fun_prop
  have hMeas (p : ℝ × ℝ) : AEStronglyMeasurable (F p) volume :=
    ((Complex.continuous_ofReal.measurable.comp (measurable_angularKernel θ)).mul
      (hW p).measurable).aestronglyMeasurable
  have hB : 0 ≤ B := (norm_nonneg _).trans (hvB (0, 0))
  have hR : 0 ≤ R := (abs_nonneg _).trans (hrB 0)
  obtain ⟨β, hβ, A, hA, hDecay⟩ := angularKernel_decay
  have hKernel (w : ℝ) (hw : w ≠ 0) :
      |angularKernel θ w| ≤ A * |w|⁻¹ ^ (2 : ℕ) * Real.exp (-β * |w|) := by
    refine (hDecay θ hθ w hw).trans_eq ?_
    rw [div_eq_mul_inv, inv_pow]
    ring
  have hDom (p₀ : ℝ × ℝ) : ∃ envelope : ℝ → ℝ, Integrable envelope ∧
      ∀ p ∈ Metric.closedBall p₀ 1, ∀ w, ‖F p w‖ ≤ envelope w := by
    let K := Icc (p₀.1 - 1) (p₀.1 + 1) ×ˢ Icc (p₀.2 - 1 - R) (p₀.2 + 1 + R)
    have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M₀, hM₀⟩ := hK.exists_bound_of_continuousOn hv₂.continuousOn
    let M := max M₀ 0
    have hM : 0 ≤ M := le_max_right _ _
    let C := M * R ^ (2 : ℕ) + 2 * B
    have hC : 0 ≤ C := by dsimp only [C]; positivity
    let envelope (w : ℝ) := (A * C) * ((1 + |w| ^ (0 : ℕ)) * Real.exp (-β * |w|))
    have hEnvelope : Integrable envelope := integrable_symmetricKernelEnvelope (A * C) β 0 hβ
    have hBound (p : ℝ × ℝ) (hp : p ∈ Metric.closedBall p₀ 1) (w : ℝ) : ‖F p w‖ ≤ envelope w := by
      have hpCoord : |p.1 - p₀.1| ≤ 1 ∧ |p.2 - p₀.2| ≤ 1 := by
        simpa only [Prod.dist_eq, max_le_iff, Real.dist_eq] using Metric.mem_closedBall.mp hp
      let D (z : ℝ) := ‖symmetricIncrement (fun x => v (p.1, x)) (r p.1 * z) p.2‖
      have hZero : D 0 = 0 := by simp [D, symmetricIncrement, ← two_mul]
      have hNear (z : ℝ) (hz : |z| ≤ 1) : |D z| ≤ C * |z| ^ (2 : ℕ) := by
        have hDisp : |r p.1 * z| ≤ R := by
          rw [abs_mul, ← mul_one R]
          exact mul_le_mul (hrB p.1) hz (abs_nonneg _) hR
        have hLocal (y : ℝ) (hy : y ∈ Icc (p.2 - |r p.1 * z|) (p.2 + |r p.1 * z|)) :
            ‖v₂ (p.1, y)‖ ≤ M := by
          have ht := abs_le.mp hpCoord.1
          have hx := abs_le.mp hpCoord.2
          have hpK : (p.1, y) ∈ K := by
            change (p₀.1 - 1 ≤ p.1 ∧ p.1 ≤ p₀.1 + 1) ∧
              (p₀.2 - 1 - R ≤ y ∧ y ≤ p₀.2 + 1 + R)
            exact ⟨⟨by linarith only [ht.1], by linarith only [ht.2]⟩,
              ⟨by linarith only [hx.1, hy.1, hDisp], by linarith only [hx.2, hy.2, hDisp]⟩⟩
          exact (hM₀ (p.1, y) hpK).trans (le_max_left _ _)
        have hTaylor := symmetricIncrement_norm_le_of_local_second (x := p.2) (z := r p.1 * z)
          hM (hD₁ p.1) (hD₂ p.1) hLocal
        have hPower : |r p.1| ^ (2 : ℕ) ≤ R ^ (2 : ℕ) :=
          pow_le_pow_left₀ (abs_nonneg _) (hrB p.1) _
        change |‖symmetricIncrement (fun x => v (p.1, x)) (r p.1 * z) p.2‖| ≤ _
        rw [abs_of_nonneg (norm_nonneg _)]
        calc
          _ ≤ M * |r p.1 * z| ^ (2 : ℕ) := hTaylor
          _ = (M * |r p.1| ^ (2 : ℕ)) * |z| ^ (2 : ℕ) := by rw [abs_mul, mul_pow, mul_assoc]
          _ ≤ C * |z| ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right
              ((mul_le_mul_of_nonneg_left hPower hM).trans
                (le_add_of_nonneg_right (mul_nonneg (by norm_num) hB))) (sq_nonneg _)
      have hFar (z : ℝ) (_ : 1 ≤ |z|) : |D z| ≤ C * (1 + |z| ^ (0 : ℕ)) := by
        change |‖symmetricIncrement (fun x => v (p.1, x)) (r p.1 * z) p.2‖| ≤ _
        rw [abs_of_nonneg (norm_nonneg _)]
        calc
          _ ≤ 2 * B := symmetricIncrement_norm_le (fun x => hvB (p.1, x))
          _ ≤ C := le_add_of_nonneg_left (by positivity)
          _ ≤ C * (1 + |z| ^ (0 : ℕ)) :=
            le_mul_of_one_le_right hC (le_add_of_nonneg_right (by positivity))
      simpa only [F, D, envelope, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (norm_nonneg _)] using
        kernel_mul_symmetricDifference_le hA hC hZero hKernel hNear hFar w
    exact ⟨envelope, hEnvelope, hBound⟩
  constructor
  · rw [continuous_iff_continuousAt]
    intro p₀
    obtain ⟨envelope, hEnvelope, hBound⟩ := hDom p₀
    change Tendsto (fun p => ∫ w, F p w) (𝓝 p₀) (𝓝 (∫ w, F p₀ w))
    apply tendsto_integral_filter_of_dominated_convergence envelope
    · exact Eventually.of_forall hMeas
    · filter_upwards [Metric.closedBall_mem_nhds p₀ zero_lt_one] with p hp
      exact Eventually.of_forall (hBound p hp)
    · exact hEnvelope
    · exact Eventually.of_forall fun w => (hP w).continuousAt.tendsto
  · intro p
    obtain ⟨envelope, hEnvelope, hBound⟩ := hDom p
    have hp : p ∈ Metric.closedBall p 1 := Metric.mem_closedBall_self zero_le_one
    change Integrable (F p)
    exact hEnvelope.mono' (hMeas p) (Eventually.of_forall (hBound p hp))

/-- The exact frozen kernel gives a jointly continuous function of time
and position when the profile and its second spatial jet are continuous. -/
theorem continuous_frozenConvolution_spacetime {θ B R : ℝ} {r : ℝ → ℝ}
    {v v₁ v₂ : ℝ × ℝ → ℂ} (hθ : θ ∈ Icc (0 : ℝ) (3 / 2))
    (hr : Continuous r) (hrB : ∀ t, |r t| ≤ R)
    (hv : Continuous v) (hv₂ : Continuous v₂) (hvB : ∀ p, ‖v p‖ ≤ B)
    (hD₁ : ∀ t x, HasDerivAt (fun y => v (t, y)) (v₁ (t, x)) x)
    (hD₂ : ∀ t x, HasDerivAt (fun y => v₁ (t, y)) (v₂ (t, x)) x) :
    Continuous (fun p : ℝ × ℝ => frozenConvolution θ (r p.1) (fun x => v (p.1, x)) p.2) :=
  (continuous_integrable_frozenConvolution_spacetime hθ hr hrB hv hv₂ hvB hD₁ hD₂).1

end DropFormation.Manuscript.AppE.Lemma01PairFrozenSpacetimeContinuity
