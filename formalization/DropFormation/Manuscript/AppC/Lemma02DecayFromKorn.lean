import DropFormation.Manuscript.AppC.Lemma02PhysicalPressure
import DropFormation.Manuscript.AppC.Lemma02TubeIntegrability

/-!
# Tube decay using the uniform slab Korn estimate
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppC.Lemma02TubeDecay

open AppA.Lemma03LocalMollify Lemma02DecayFromSlabs Lemma02EnergyGeometry Lemma02RampCancellation
open Lemma02SlabTraction Lemma02Stress
open S02.Prop01Balance (sectionPoint)

private theorem isFiniteMeasure_rampSlab_Icc_of_radius_upper {h : ℝ → ℝ} {a b : ℝ}
    (hh : ∀ z ∈ Icc a b, h z ≤ (11 / 10 : ℝ)) :
    IsFiniteMeasure (volume.restrict (rampSlab h (Icc a b))) := by
  let B : ℝ := |a| + |b|
  have hB : 0 ≤ B := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hSub : rampSlab h (Icc a b) ⊆ Metric.closedBall (0 : Cartesian) (B + 2) := by
    intro x hx
    let y : Transverse := WithLp.toLp 2 ![x 0, x 1]
    have hY : ‖y‖ ≤ (11 / 10 : ℝ) := hx.2.le.trans (hh _ hx.1)
    have hX : |x 2| ≤ B := by
      dsimp only [B]
      apply abs_le.mpr
      exact ⟨by linarith only [neg_abs_le a, abs_nonneg b, hx.1.1],
        by linarith only [le_abs_self b, abs_nonneg a, hx.1.2]⟩
    have hNormSq : ‖x‖ ^ 2 = ‖y‖ ^ 2 + (x 2) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      simp [y, Fin.sum_univ_three, Fin.sum_univ_two]
    have hYSq := (sq_le_sq₀ (norm_nonneg y) (by norm_num)).mpr hY
    have hXSq := (sq_le_sq₀ (abs_nonneg _) hB).mpr hX
    rw [sq_abs] at hXSq
    rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg x) (by positivity), hNormSq]
    nlinarith only [hYSq, hXSq, hB]
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  exact ((Metric.isBounded_closedBall (x := (0 : Cartesian)) (r := B + 2)).subset hSub).measure_lt_top

/-- The pressure term in the decay follows from the pair's traction law. The remaining
slab estimate is the uniform Korn bound for the mean-subtracted velocity. -/
theorem exists_decay_of_uniform_radiusSlab_Korn {V : ℝ} (hV : 0 ≤ V) :
    ∃ θ : ℝ, θ ∈ Ioo (0 : ℝ) 1 ∧ ∀ (h : ℝ → ℝ) (a b : ℝ),
      ContDiff ℝ 1 h → (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      (∀ z, |deriv h z| ≤ 1 / 40) →
      ∀ (w : Cartesian → Cartesian) (p : Cartesian → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian),
      WeakDerivative volume (rampSlab h (Icc a b)) w A →
      MemLp w 2 (volume.restrict (rampSlab h (Icc a b))) →
      MemLp p 2 (volume.restrict (rampSlab h (Icc a b))) →
      MemLp A 2 (volume.restrict (rampSlab h (Icc a b))) →
      (∀ᵐ x ∂(volume.restrict (rampSlab h (Icc a b))), divergenceOf (A x) = 0) →
      (∀ᵐ z ∂(volume.restrict (Icc a b)),
        (∫ y in Metric.ball (0 : Transverse) (h z), stressColumn p A (sectionPoint y z) 2) = 0) →
      EndSupportedWeakTraction (rampSlab h (Icc a b)) a b p A →
      (∀ c : ℝ, radiusSlab h c ⊆ rampSlab h (Icc a b) → ∃ m : ℝ,
        IntegrableOn (fun x => ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) (radiusSlab h c) ∧
        (∫ x in radiusSlab h c, ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
          V * (∫ x in radiusSlab h c, strainDensity (A x))) →
      ∀ d, 1 ≤ d → d ≤ (b - a) / 2 → energy h (fun x => strainDensity (A x)) a b d ≤
        θ ^ ⌊(d - 1) / 3⌋ * energy h (fun x => strainDensity (A x)) a b 0 := by
  obtain ⟨P, _, hPressure⟩ := exists_uniform_radiusSlab_pressure
  let K := max P V
  have hK : 0 ≤ K := hV.trans (le_max_right _ _)
  refine ⟨tubeDecayFactor K, tubeDecayFactor_mem_Ioo hK, ?_⟩
  intro h a b hh hRadius hSlope w p A hDeriv hw hp hA hDiv hForce hWeak hKorn
  let Ω := rampSlab h (Icc a b)
  let _ : IsFiniteMeasure (volume.restrict Ω) :=
    isFiniteMeasure_rampSlab_Icc_of_radius_upper (fun z _ => (hRadius z).2)
  obtain ⟨hF, hP₂, hPair, hColumn⟩ := ramp_integrability hw hp hA
  have hLocal : HasRadiusSlabEstimates h Ω w p A K := by
    intro c hc
    have hμ : volume.restrict (radiusSlab h c) ≤ volume.restrict Ω := Measure.restrict_mono hc le_rfl
    have hE := hF.mono_set hc
    have hEnergy₀ : 0 ≤ ∫ x in radiusSlab h c, strainDensity (A x) :=
      integral_nonneg fun x => strainDensity_nonneg (A x)
    have hPressureHere := hPressure h a b c hh hRadius hSlope hc p A
      (hp.mono_measure hμ) (hA.mono_measure hμ) hE hWeak
    obtain ⟨m, hm, hBound⟩ := hKorn c hc
    exact ⟨m, hm, hPressureHere.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hEnergy₀),
      hBound.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hEnergy₀)⟩
  exact strain_decay_of_weak_traction_and_radiusSlabs hh.continuous.measurable hK
    (fun z _ => hRadius z) hDeriv hw hA hDiv hF hP₂ hPair hColumn hForce hWeak hLocal

end DropFormation.Manuscript.AppC.Lemma02TubeDecay
