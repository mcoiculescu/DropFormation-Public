import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppA.Lemma03EndReflection

/-!
# Extension across an affine end chart

An isometric, measure-preserving affine chart transfers even reflection across
a flat face to physical coordinates. The reflected pair agrees with the original
pair on the interior half and its squared `L²` norms grow by at most a factor two.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactReflection

open Lemma03AffineTransport Lemma03EndReflection
open Lemma03LocalMollify (WeakDerivative)

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pull back to the symmetric end chart, reflect, and return to the original
coordinates. The supplied preimage identity identifies the interior half. -/
theorem exists_affine_evenEnd_extension (μ : Measure X) [SFinite μ]
    (B : (X × ℝ) ≃L[ℝ] (X × ℝ)) (b : X × ℝ)
    (hF : MeasurePreserving (affineChart B b) (μ.prod volume) (μ.prod volume))
    (hB : ‖B.toContinuousLinearMap‖ ≤ 1) (hBinv : ‖B.symm.toContinuousLinearMap‖ ≤ 1)
    {A Ω : Set (X × ℝ)} (hA : MeasurableSet A) [IsFiniteMeasure ((μ.prod volume).restrict A)]
    (hSym : ∀ p, endReflection p ∈ A ↔ p ∈ A) (hΩ : MeasurableSet Ω)
    (hHalf : affineChart B b ⁻¹' Ω = positiveHalf A)
    {u : X × ℝ → F} {D : X × ℝ → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 ((μ.prod volume).restrict Ω))
    (hD : MemLp D 2 ((μ.prod volume).restrict Ω))
    (hWeak : WeakDerivative (μ.prod volume) Ω u D) :
    let U := (affineChart B b).symm ⁻¹' A
    ∃ (w : X × ℝ → F) (J : X × ℝ → (X × ℝ) →L[ℝ] F),
      MemLp w 2 ((μ.prod volume).restrict U) ∧ MemLp J 2 ((μ.prod volume).restrict U) ∧
      WeakDerivative (μ.prod volume) U w J ∧ EqOn w u Ω ∧ EqOn J D Ω ∧
      eLpNorm w 2 ((μ.prod volume).restrict U) ^ (2 : ℝ) =
        2 * eLpNorm u 2 ((μ.prod volume).restrict Ω) ^ (2 : ℝ) ∧
      eLpNorm J 2 ((μ.prod volume).restrict U) ^ (2 : ℝ) ≤
        2 * eLpNorm D 2 ((μ.prod volume).restrict Ω) ^ (2 : ℝ) := by
  let ν := μ.prod (volume : Measure ℝ)
  let u₀ := u ∘ affineChart B b
  let D₀ := affinePullbackDerivative B b D
  have hu₀ : MemLp u₀ 2 (ν.restrict (positiveHalf A)) := by
    rw [← hHalf]
    exact memLp_affinePullback B b hF hΩ hu
  have hD₀ : MemLp D₀ 2 (ν.restrict (positiveHalf A)) := by
    rw [← hHalf]
    exact memLp_affinePullbackDerivative B b hF hΩ hD
  have hWeak₀ : WeakDerivative ν (positiveHalf A) u₀ D₀ := by
    rw [← hHalf]
    exact weakDerivative_affinePullback B b hF hΩ hWeak
  have hu₀norm : eLpNorm u₀ 2 (ν.restrict (positiveHalf A)) = eLpNorm u 2 (ν.restrict Ω) := by
    rw [← hHalf]
    exact eLpNorm_affinePullback B b hF hΩ hu.aestronglyMeasurable
  have hD₀norm : eLpNorm D₀ 2 (ν.restrict (positiveHalf A)) ≤ eLpNorm D 2 (ν.restrict Ω) := by
    rw [← hHalf]
    refine (eLpNorm_affinePullbackDerivative_le B b hF hΩ hD.aestronglyMeasurable).trans ?_
    have hle : ENNReal.ofReal ‖B.toContinuousLinearMap‖ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hB
    exact mul_le_of_le_one_left' hle
  let w₀ := evenEndValue u₀
  let J₀ := evenEndDerivative D₀
  obtain ⟨hw₀, hJ₀⟩ := memLp_evenEndPair μ hA hSym hu₀ hD₀
  have hEven := weakDerivative_evenEndPair μ hA hSym hu₀ hD₀ hWeak₀
  obtain ⟨hwSq, hJSq⟩ := sq_eLpNorm_evenEndPair μ hA hSym hu₀ hD₀
  let c := -B.symm b
  have hInv : (affineChart B.symm c : X × ℝ → X × ℝ) = (affineChart B b).symm := by
    funext x
    rw [affineChart_apply, affineChart_symm_apply, map_sub, sub_eq_add_neg]
  have hFinv : MeasurePreserving (affineChart B.symm c) ν ν := by
    rw [hInv]
    exact hF.symm (affineChart B b).toMeasurableEquiv
  let w := w₀ ∘ (affineChart B b).symm
  let J := affinePullbackDerivative B.symm c J₀
  let U := (affineChart B b).symm ⁻¹' A
  have hw : MemLp w 2 (ν.restrict U) := by
    simpa only [hInv] using memLp_affinePullback B.symm c hFinv hA hw₀
  have hJ : MemLp J 2 (ν.restrict U) := by
    simpa only [hInv] using memLp_affinePullbackDerivative B.symm c hFinv hA hJ₀
  have hWeak' : WeakDerivative ν U w J := by
    simpa only [hInv] using weakDerivative_affinePullback B.symm c hFinv hA hEven
  have hwNorm : eLpNorm w 2 (ν.restrict U) = eLpNorm w₀ 2 (ν.restrict A) := by
    simpa only [hInv] using eLpNorm_affinePullback B.symm c hFinv hA hw₀.aestronglyMeasurable
  have hJNorm : eLpNorm J 2 (ν.restrict U) ≤ eLpNorm J₀ 2 (ν.restrict A) := by
    have hle : ENNReal.ofReal ‖B.symm.toContinuousLinearMap‖ ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal hBinv
    have hNorm := eLpNorm_affinePullbackDerivative_le (p := 2) B.symm c hFinv hA
      hJ₀.aestronglyMeasurable
    rw [hInv] at hNorm
    exact hNorm.trans (mul_le_of_le_one_left' hle)
  have hPositive {x : X × ℝ} (hx : x ∈ Ω) : 0 < ((affineChart B b).symm x).2 := by
    have hx' : (affineChart B b).symm x ∈ positiveHalf A := by
      rw [← hHalf]
      simpa only [mem_preimage, Homeomorph.apply_symm_apply] using hx
    exact hx'.2
  refine ⟨w, J, hw, hJ, hWeak', ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [w, Function.comp_apply, w₀, evenEndValue, (hPositive hx).le, ↓reduceIte,
      u₀, Homeomorph.apply_symm_apply]
  · intro x hx
    apply ContinuousLinearMap.ext
    intro e
    simp only [J, affinePullbackDerivative, ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, hInv, J₀, evenEndDerivative, (hPositive hx).le, ↓reduceIte,
      D₀, Homeomorph.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  · rw [hwNorm, hwSq, hu₀norm]
  · calc
      _ ≤ eLpNorm J₀ 2 (ν.restrict A) ^ (2 : ℝ) := ENNReal.rpow_le_rpow hJNorm (by norm_num)
      _ = 2 * eLpNorm D₀ 2 (ν.restrict (positiveHalf A)) ^ (2 : ℝ) := hJSq
      _ ≤ _ := mul_le_mul' le_rfl (ENNReal.rpow_le_rpow hD₀norm (by norm_num))

end DropFormation.Manuscript.AppA.Lemma02FixedDomainCompactReflection
