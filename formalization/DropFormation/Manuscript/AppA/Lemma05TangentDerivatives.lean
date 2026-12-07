import DropFormation.Manuscript.AppA.Lemma01LpRestriction
import DropFormation.Manuscript.AppA.Lemma03Translation
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Distribution.TestFunction
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Tangential derivatives from translated weak solutions

A cutoff translation is an ordinary translation on the patch where the
cutoff equals one. Moving this translation to a smooth compactly supported
test identifies the parameter derivatives of the weak solution with
distributional derivatives on that patch.
-/

namespace DropFormation.Manuscript.AppA.Lemma05TangentDerivatives

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

noncomputable section

variable {W : Opens Cartesian}

abbrev AmbientLp := Lp ℝ 2 (volume : Measure Cartesian)
abbrev PatchLp (Ω : Set Cartesian) := Lp ℝ 2 (volume.restrict Ω)

/-- The adjoint derivative on scalar tests in the direction of translation. -/
def adjointTestDerivative (e : Cartesian) : 𝓓(W, ℝ) →L[ℝ] 𝓓(W, ℝ) :=
  TestFunction.lineDerivCLM ℝ (-e)

theorem adjointTestDerivative_apply (e : Cartesian) (φ : 𝓓(W, ℝ)) (x : Cartesian) :
    adjointTestDerivative e φ x = fderiv ℝ φ x (-e) := by
  change (TestFunction.lineDerivCLM ℝ (-e) φ : 𝓓(W, ℝ)) x = _
  rw [TestFunction.lineDerivCLM_apply, ite_eq_left (by simp)]
  exact ((φ.contDiff.differentiable (by simp)) x).lineDeriv_eq_fderiv

/-- Distributional differentiation against the adjoint test derivative. -/
def distributionalDerivative (e : Cartesian) (T : 𝓓(W, ℝ) →ₗ[ℝ] ℝ) : 𝓓(W, ℝ) →ₗ[ℝ] ℝ :=
  T.comp (adjointTestDerivative e).toLinearMap

@[simp] theorem distributionalDerivative_apply (e : Cartesian) (T : 𝓓(W, ℝ) →ₗ[ℝ] ℝ)
    (φ : 𝓓(W, ℝ)) :
    distributionalDerivative e T φ = T (adjointTestDerivative e φ) := rfl

theorem iterated_distributionalDerivative_apply (e : Cartesian) (T : 𝓓(W, ℝ) →ₗ[ℝ] ℝ)
    (n : ℕ) (φ : 𝓓(W, ℝ)) :
    (distributionalDerivative e)^[n] T φ =
      T ((adjointTestDerivative (W := W) e)^[n] φ) := by
  induction n generalizing φ with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', distributionalDerivative_apply, ih, ← Function.iterate_succ_apply]

/-- Pair with a compact test translated in the opposite direction. -/
def shiftedPair (u : AmbientLp) (e : Cartesian) (φ : 𝓓(W, ℝ)) (t : ℝ) : ℝ :=
  ∫ x : Cartesian, φ (x - t • e) * u x

/-- Moving an ordinary Cartesian translation from the field to the test
preserves the integral. -/
theorem integral_pair_translated_eq (u : AmbientLp) (e : Cartesian) (φ : 𝓓(W, ℝ)) (t : ℝ) :
    (∫ x : Cartesian, φ x * u (x + t • e)) = shiftedPair u e φ t := by
  have hmp : MeasurePreserving (MeasurableEquiv.addRight (t • e)) volume volume :=
    measurePreserving_add_right (volume : Measure Cartesian) (t • e)
  simpa only [shiftedPair, MeasurableEquiv.coe_addRight, add_sub_cancel_right] using
    hmp.integral_comp' (fun x : Cartesian => φ (x - t • e) * u x)

private theorem hasDerivAt_shifted_product (u : AmbientLp) (e : Cartesian) (φ : 𝓓(W, ℝ))
    (x : Cartesian) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (x - s • e) * u x)
      (adjointTestDerivative e φ (x - t • e) * u x) t := by
  have hLine : HasDerivAt (fun s : ℝ => x - s • e) (-e) t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const e).const_sub x
  rw [adjointTestDerivative_apply]
  exact (((φ.contDiff.differentiable (by simp) _).hasFDerivAt).comp_hasDerivAt t hLine).mul_const _

/-- The compact support of the differentiated test gives an integrable
bound uniform for translations in a neighborhood of each parameter. -/
theorem hasDerivAt_shiftedPair (u : AmbientLp) (e : Cartesian) (φ : 𝓓(W, ℝ)) (t : ℝ) :
    HasDerivAt (shiftedPair u e φ) (shiftedPair u e (adjointTestDerivative e φ) t) t := by
  let ψ := adjointTestDerivative e φ
  obtain ⟨C, hC⟩ := ψ.continuous.bounded_above_of_compact_support ψ.hasCompactSupport
  obtain ⟨R, hR⟩ := ψ.hasCompactSupport.isBounded.subset_closedBall (0 : Cartesian)
  let K := closedBall (0 : Cartesian) (R + (‖t‖ + 1) * ‖e‖)
  have hK : MeasurableSet K := measurableSet_closedBall
  let _ : IsFiniteMeasure ((volume : Measure Cartesian).restrict K) :=
    isFiniteMeasure_restrict.2 (isCompact_closedBall _ _).measure_lt_top.ne
  have huK : MemLp (u : Cartesian → ℝ) 2 (volume.restrict K) :=
    (Lp.memLp u).mono_measure Measure.restrict_le_self
  have hBoundInt : Integrable (K.indicator (fun x => C * ‖u x‖)) volume :=
    (integrable_indicator_iff hK).mpr (((huK.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)).norm).const_mul C)
  have hShift (s : ℝ) :
      MeasurePreserving (fun x : Cartesian => x - s • e) volume volume := by
    simpa only [sub_eq_add_neg] using measurePreserving_add_right
      (volume : Measure Cartesian) (-(s • e))
  have hMeas (f : Cartesian → ℝ) (hf : Continuous f) (s : ℝ) :
      AEStronglyMeasurable (fun x : Cartesian => f (x - s • e) * u x) volume :=
    (hf.comp (continuous_id.sub continuous_const)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable u)
  have hInitial : Integrable (fun x : Cartesian => φ (x - t • e) * u x) volume :=
    ((φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport :
      MemLp (φ : Cartesian → ℝ) 2 volume).comp_measurePreserving (hShift t)).integrable_mul
      (Lp.memLp u)
  have hMajorant (x : Cartesian) (s : ℝ) (hs : s ∈ ball t 1) :
      ‖ψ (x - s • e) * u x‖ ≤ K.indicator (fun y => C * ‖u y‖) x := by
    by_cases hx : x ∈ K
    · rw [indicator_of_mem hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    · have hs' : ‖s - t‖ < 1 := by simpa only [mem_ball, dist_eq_norm] using hs
      have hsNorm : ‖s‖ ≤ ‖t‖ + 1 := by
        calc
          ‖s‖ = ‖(s - t) + t‖ := by rw [sub_add_cancel]
          _ ≤ ‖s - t‖ + ‖t‖ := norm_add_le _ _
          _ ≤ _ := by linarith only [hs']
      have hOutside : x - s • e ∉ tsupport ψ := by
        intro hz
        apply hx
        change x ∈ closedBall (0 : Cartesian) (R + (‖t‖ + 1) * ‖e‖)
        rw [mem_closedBall, dist_zero_right]
        have hzNorm : ‖x - s • e‖ ≤ R := by
          simpa only [mem_closedBall, dist_zero_right] using hR hz
        calc
          ‖x‖ = ‖(x - s • e) + s • e‖ := by rw [sub_add_cancel]
          _ ≤ ‖x - s • e‖ + ‖s • e‖ := norm_add_le _ _
          _ ≤ _ := by
            rw [norm_smul]
            exact add_le_add hzNorm (mul_le_mul_of_nonneg_right hsNorm (norm_nonneg _))
      rw [indicator_of_notMem hx, image_eq_zero_of_notMem_tsupport hOutside, zero_mul, norm_zero]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := fun s x => φ (x - s • e) * u x)
    (F' := fun s x => ψ (x - s • e) * u x) (ball_mem_nhds t (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall (hMeas φ φ.continuous)) hInitial (hMeas ψ ψ.continuous t)
    (Eventually.of_forall hMajorant) hBoundInt
    (Eventually.of_forall fun x s _ => hasDerivAt_shifted_product u e φ x s)).2

theorem iteratedDeriv_shiftedPair (u : AmbientLp) (e : Cartesian) (φ : 𝓓(W, ℝ)) (n : ℕ) :
    iteratedDeriv n (shiftedPair u e φ) =
      shiftedPair u e ((adjointTestDerivative (W := W) e)^[n] φ) := by
  induction n with
  | zero => rw [iteratedDeriv_zero]; rfl
  | succ n ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    exact funext fun t => (hasDerivAt_shiftedPair u e _ t).deriv

private theorem testMemLp (Ω : Set Cartesian) (φ : 𝓓(W, ℝ)) :
    MemLp (φ : Cartesian → ℝ) 2 (volume.restrict Ω) :=
  φ.continuous.memLp_of_hasCompactSupport φ.hasCompactSupport

/-- Integration against a fixed compactly supported test is a continuous
linear functional on a patch's L² space. -/
def pairing (Ω : Set Cartesian) (φ : 𝓓(W, ℝ)) : PatchLp Ω →L[ℝ] ℝ :=
  innerSL ℝ ((testMemLp Ω φ).toLp φ)

theorem pairing_apply (Ω : Set Cartesian) (φ : 𝓓(W, ℝ)) (v : PatchLp Ω) :
    pairing Ω φ v = ∫ x in Ω, φ x * v x := by
  rw [pairing, innerSL_apply_apply, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(testMemLp Ω φ).coeFn_toLp] with x hx
  rw [hx, Real.inner_apply]

private theorem test_eq_zero_off (φ : 𝓓(W, ℝ)) {x : Cartesian} (hx : x ∉ (W : Set Cartesian)) :
    φ x = 0 :=
  image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h))

private theorem integral_restrict_test {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (hSub : (W : Set Cartesian) ⊆ Ω) (φ : 𝓓(W, ℝ)) (v : Cartesian → ℝ) :
    (∫ x in Ω, φ x * v x) = ∫ x : Cartesian, φ x * v x := by
  rw [← integral_indicator hΩ]
  apply integral_congr_ae
  exact Eventually.of_forall fun x => by
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx]
    · rw [indicator_of_notMem hx]
      dsimp only
      rw [test_eq_zero_off φ (fun h => hx (hSub h)), zero_mul]

theorem pairing_eq_shiftedPair_of_ae {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (hSub : (W : Set Cartesian) ⊆ Ω) (φ : 𝓓(W, ℝ)) (v : PatchLp Ω)
    (u : AmbientLp) (e : Cartesian) (t : ℝ)
    (hCov : ∀ᵐ x ∂volume.restrict Ω, x ∈ (W : Set Cartesian) → v x = u (x + t • e)) :
    pairing Ω φ v = shiftedPair u e φ t := by
  rw [pairing_apply]
  calc
    _ = ∫ x in Ω, φ x * u (x + t • e) := by
      apply integral_congr_ae
      filter_upwards [hCov] with x hx
      by_cases hxW : x ∈ (W : Set Cartesian)
      · rw [hx hxW]
      · rw [test_eq_zero_off φ hxW, zero_mul, zero_mul]
    _ = ∫ x : Cartesian, φ x * u (x + t • e) := integral_restrict_test hΩ hSub φ _
    _ = _ := integral_pair_translated_eq u e φ t

/-- All fixed-direction parameter derivatives are the corresponding
distributional derivatives on the patch of ordinary translation. The
ambient representative can be the zero extension of the original field. -/
theorem iteratedDeriv_is_weak_derivative {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (hSub : (W : Set Cartesian) ⊆ Ω) (u : AmbientLp) (e : Cartesian)
    (F : ℝ → PatchLp Ω) (n : ℕ) (hF : ContDiffAt ℝ n F 0)
    (hCov : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ᵐ x ∂volume.restrict Ω,
      x ∈ (W : Set Cartesian) → F t x = u (x + t • e)) (φ : 𝓓(W, ℝ)) :
    (∫ x in (W : Set Cartesian), φ x * iteratedDeriv n F 0 x) =
      ∫ x in (W : Set Cartesian), (adjointTestDerivative (W := W) e)^[n] φ x * u x := by
  have hPair : (fun t => pairing Ω φ (F t)) =ᶠ[𝓝 (0 : ℝ)] shiftedPair u e φ :=
    hCov.mono fun t ht => pairing_eq_shiftedPair_of_ae hΩ hSub φ (F t) u e t ht
  have hComp : iteratedDeriv n (fun t => pairing Ω φ (F t)) 0 =
      pairing Ω φ (iteratedDeriv n F 0) := by
    simp only [iteratedDeriv_eq_iteratedFDeriv]
    change iteratedFDeriv ℝ n ((pairing Ω φ) ∘ F) 0 (fun _ : Fin n => 1) = _
    rw [(pairing Ω φ).iteratedFDeriv_comp_left hF le_rfl]; rfl
  have hPairDeriv := Filter.EventuallyEq.iteratedDeriv_eq n hPair
  rw [hComp, iteratedDeriv_shiftedPair] at hPairDeriv
  let ψ : 𝓓(W, ℝ) := (adjointTestDerivative (W := W) e)^[n] φ
  change (∫ x in (W : Set Cartesian), φ x * iteratedDeriv n F 0 x) =
    ∫ x in (W : Set Cartesian), ψ x * u x
  calc
    _ = pairing Ω φ (iteratedDeriv n F 0) := by
      rw [pairing_apply, integral_restrict_test hΩ hSub φ,
        integral_restrict_test W.isOpen.measurableSet subset_rfl φ]
    _ = shiftedPair u e ψ 0 := hPairDeriv
    _ = _ := by
      simp only [shiftedPair, zero_smul, sub_zero]
      exact (integral_restrict_test W.isOpen.measurableSet subset_rfl ψ _).symm

/-- A cutoff translation in a fixed Cartesian direction. -/
def cutoffTranslate (ζ : Cartesian → ℝ) (e : Cartesian) (t : ℝ) (x : Cartesian) : Cartesian :=
  x + (t * ζ x) • e

/-- The covariance of the solution family under cutoff translation need
only be supplied in the weak L² sense. -/
theorem iteratedDeriv_of_cutoffTranslate {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (hSub : (W : Set Cartesian) ⊆ Ω) (u : AmbientLp) (ζ : Cartesian → ℝ) (e : Cartesian)
    (hPlateau : EqOn ζ (fun _ => 1) (W : Set Cartesian))
    (F : ℝ → PatchLp Ω) (n : ℕ) (hF : ContDiffAt ℝ n F 0)
    (hCov : ∀ᶠ t in 𝓝 (0 : ℝ), F t =ᵐ[volume.restrict Ω]
      fun x => u (cutoffTranslate ζ e t x)) (φ : 𝓓(W, ℝ)) :
    (∫ x in (W : Set Cartesian), φ x * iteratedDeriv n F 0 x) =
      ∫ x in (W : Set Cartesian), (adjointTestDerivative (W := W) e)^[n] φ x * u x := by
  apply iteratedDeriv_is_weak_derivative hΩ hSub u e F n hF _ φ
  filter_upwards [hCov] with t ht
  filter_upwards [ht] with x hx
  intro hxW
  simpa only [cutoffTranslate, hPlateau hxW, mul_one] using hx

end

end DropFormation.Manuscript.AppA.Lemma05TangentDerivatives
