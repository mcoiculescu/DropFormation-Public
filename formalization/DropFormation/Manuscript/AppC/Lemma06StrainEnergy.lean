import DropFormation.Manuscript.AppC.Lemma03StrainHilbert
import DropFormation.Manuscript.AppC.Lemma06MatchedStress

/-!
# Strain of the difference before window decay in Lemma C.6

Both comparison velocities are measured against the same stretching field.
The original gradient estimate is restricted to the common tube and the
fixed-force strain estimate is restricted from the infinite cutoff tube.
-/

namespace DropFormation.Manuscript.AppC.Lemma06StrainEnergy

open Filter MeasureTheory Set
open scoped InnerProductSpace
open Lemma02RampCancellation Lemma02Stress Lemma03StrainHilbert Lemma06Cutoff Lemma06MatchedStress

private theorem norm_columns_adjoint (A : Cartesian →L[ℝ] Cartesian) :
    ‖columns A.adjoint‖ = ‖columns A‖ := by
  have hEntry (i j : Fin 3) : A.adjoint (EuclideanSpace.single j 1) i =
      A (EuclideanSpace.single i 1) j := by
    simpa [EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
      A.adjoint_inner_right (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, columns_apply, hEntry]
  exact Finset.sum_comm

theorem strainDensity_le_gradientDensity (A : Cartesian →L[ℝ] Cartesian) :
    strainDensity A ≤ gradientDensity A := by
  rw [← norm_columns_strain_sq, ← norm_columns_sq]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).2
  simp only [strain, map_smul, map_add, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num :
    (0 : ℝ) ≤ 1 / 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * (‖columns A‖ + ‖columns A.adjoint‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num)
    _ = ‖columns A‖ := by rw [norm_columns_adjoint]; ring

set_option maxHeartbeats 600000 in
theorem strainDensity_difference_le (A B U : Cartesian →L[ℝ] Cartesian) :
    strainDensity (A - B) ≤ 2 * (gradientDensity (A - U) + strainDensity (B - U)) := by
  have hSplit : A - B = (A - U) - (B - U) := by abel
  let D₁ : Columns := columns (strain (A - U))
  let D₂ : Columns := columns (strain (B - U))
  have hColumns : columns (strain (A - B)) = D₁ - D₂ := by
    rw [hSplit, strain_sub, map_sub]
  have hTriangle : ‖D₁ - D₂‖ ≤ ‖D₁‖ + ‖D₂‖ := norm_sub_le _ _
  have hSquare : ‖D₁ - D₂‖ ^ 2 ≤ (‖D₁‖ + ‖D₂‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).2 hTriangle
  have hFirst : strainDensity (A - B) ≤ 2 * (strainDensity (A - U) + strainDensity (B - U)) := by
    calc
      _ = ‖D₁ - D₂‖ ^ 2 := by rw [← norm_columns_strain_sq, hColumns]
      _ ≤ 2 * (‖D₁‖ ^ 2 + ‖D₂‖ ^ 2) := by nlinarith only [hSquare, sq_nonneg (‖D₁‖ - ‖D₂‖)]
      _ = _ := by simp only [D₁, D₂, norm_columns_strain_sq]
  exact hFirst.trans (mul_le_mul_of_nonneg_left
    (add_le_add (strainDensity_le_gradientDensity (A - U)) le_rfl) (by norm_num))

/-- Restrict the two background-relative bounds to the same physical tube. -/
theorem commonHalfWindow_strain_energy_le {b : ℝ → ℝ} {M : ℝ}
    {A B U : Cartesian → Cartesian →L[ℝ] Cartesian} (hM : 0 < M)
    (hA : IntegrableOn (fun x => gradientDensity (A x - U x)) (rampSlab b (Ioo (-M) M)))
    (hB : IntegrableOn (fun x => strainDensity (B x - U x))
      (rampSlab (localizedRadius M b) univ))
    (hDifference : IntegrableOn (fun x => strainDensity (A x - B x))
      (rampSlab b (Icc (-(M / 2)) (M / 2)))) :
    (∫ x in rampSlab b (Icc (-(M / 2)) (M / 2)), strainDensity (A x - B x)) ≤
      2 * ((∫ x in rampSlab b (Ioo (-M) M), gradientDensity (A x - U x)) +
        ∫ x in rampSlab (localizedRadius M b) univ, strainDensity (B x - U x)) := by
  let J := Icc (-(M / 2)) (M / 2)
  let S := rampSlab b J
  have hSubA : S ⊆ rampSlab b (Ioo (-M) M) := fun _ hx =>
    ⟨⟨by linarith only [hM, hx.1.1], by linarith only [hM, hx.1.2]⟩, hx.2⟩
  have hSubB : S ⊆ rampSlab (localizedRadius M b) univ := by
    rw [show S = rampSlab (localizedRadius M b) J from
      (rampSlab_localizedRadius_eq hM b fun _ hz => abs_le.mpr hz).symm]
    exact Lemma02EnergyGeometry.rampSlab_mono _ (subset_univ _)
  have hSA := hA.mono_set hSubA
  have hSB := hB.mono_set hSubB
  have hGradient (A₀ : Cartesian →L[ℝ] Cartesian) : 0 ≤ gradientDensity A₀ := by
    rw [← norm_columns_sq]
    positivity
  have hDominate :
      (∫ x in S, strainDensity (A x - B x)) ≤
        ∫ x in S, 2 * (gradientDensity (A x - U x) + strainDensity (B x - U x)) :=
    integral_mono_ae hDifference ((hSA.add hSB).const_mul 2)
      (Eventually.of_forall fun x => strainDensity_difference_le (A x) (B x) (U x))
  rw [integral_const_mul, integral_add hSA hSB] at hDominate
  exact hDominate.trans (mul_le_mul_of_nonneg_left
    (add_le_add
      (setIntegral_mono_set hA (Eventually.of_forall fun x => hGradient (A x - U x))
        (LE.le.eventuallyLE hSubA))
      (setIntegral_mono_set hB (Eventually.of_forall fun x => strainDensity_nonneg (B x - U x))
        (LE.le.eventuallyLE hSubB))) (by norm_num))

end DropFormation.Manuscript.AppC.Lemma06StrainEnergy
