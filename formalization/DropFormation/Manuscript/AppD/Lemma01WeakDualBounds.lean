import DropFormation.Manuscript.AppD.Lemma01WeakDual

/-!
# Uniform bounds for the compact frequency test dual

The physical boundedness hypothesis controls the weighted L¹ norm. The
restricted Fourier transform and the finite frequency measure then control
the ambient jet functional.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal FourierTransform

namespace DropFormation.Manuscript.AppD.Lemma01WeakDual

open DropFormation.Manuscript.AppD.Lemma01WeakTestNorm

theorem compactFrequencyJetDualCLM_bound {K : Set ℝ} [CompactSpace K] (hK : IsCompact K) :
    ∃ C > (0 : ℝ), ∀ g : Lp ℂ 1 (volume : Measure ℝ),
      ‖compactFrequencyJetDualCLM K hK g‖ ≤ C * ‖g‖ := by
  let μ : Measure K := Measure.comap Subtype.val volume
  let : IsFiniteMeasureOnCompacts μ := IsFiniteMeasureOnCompacts.comap' volume
    continuous_subtype_val (MeasurableEmbedding.subtype_coe hK.measurableSet)
  let c := fourierTestDerivativeConstant
  let A := μ.real Set.univ * (1 + |c|)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨A + 1, by positivity, fun g => ?_⟩
  let v := compactFrequencyFourierCLM K g
  have hv : ‖v‖ ≤ ‖g‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg g)).2
    intro x
    change ‖Real.Lp.fourierTransform g (x : ℝ)‖ ≤ ‖g‖
    rw [Real.Lp.fourierTransform_apply, Real.fourier_real_eq]
    refine (norm_integral_le_integral_norm _).trans ?_
    simp only [Circle.norm_smul, ← L1.norm_eq_integral_norm]
    exact le_rfl
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro j
  let p := fun x : K => v x * ((j x).1 - c • (j x).2.2)
  have hp (x : K) : ‖p x‖ ≤ (1 + |c|) * ‖g‖ * ‖j‖ := by
    have hj := j.norm_coe_le_norm x
    have h₀ := (norm_fst_le (j x)).trans hj
    have h₂ := (norm_snd_le (j x).2).trans ((norm_snd_le (j x)).trans hj)
    simp only [p, norm_mul]
    calc
      _ ≤ ‖v x‖ * (‖(j x).1‖ + ‖c • (j x).2.2‖) :=
        mul_le_mul_of_nonneg_left (norm_sub_le _ _) (norm_nonneg _)
      _ ≤ ‖g‖ * (‖j‖ + |c| * ‖j‖) := by
        rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul ((v.norm_coe_le_norm x).trans hv)
          (add_le_add h₀ (mul_le_mul_of_nonneg_left h₂ (abs_nonneg _)))
          (by positivity) (norm_nonneg _)
      _ = _ := by ring
  have hi : Integrable p μ :=
    (v.continuous.mul (j.continuous.fst.sub (j.continuous.snd.snd.const_smul c))
      ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ‖ambientJetPairing μ c v j‖ ≤ (A + 1) * ‖g‖ * ‖j‖
  rw [ambientJetPairing_apply]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono hi.norm (integrable_const _) hp).trans ?_)
  rw [integral_const, smul_eq_mul]
  calc
    _ = A * ‖g‖ * ‖j‖ := by dsimp [A]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
        (norm_nonneg _)) (norm_nonneg _)

end DropFormation.Manuscript.AppD.Lemma01WeakDual

