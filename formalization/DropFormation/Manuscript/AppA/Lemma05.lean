import DropFormation.Manuscript.AppA.Lemma05InteriorSchauder
import DropFormation.Manuscript.AppA.Lemma05LittleHolderLocal
import DropFormation.Manuscript.AppA.Lemma05TubeCover
import DropFormation.Manuscript.AppA.Lemma05WeakApproxNormalized
import DropFormation.Manuscript.AppA.Lemma05WeakApproxLittleComparison
import DropFormation.Manuscript.AppA.Lemma05WeakApproxCapSequenceConstruction

namespace DropFormation.Manuscript.AppA.Lemma05WeakApprox

/-- The manuscript's boundary point argument followed by its finite local cover. -/
theorem curved_apriori_boundary_little : Lemma05LittleHolderLocal.CurvedAprioriBoundaryLittleInput :=
  Lemma05CurvedApriori.curved_apriori_boundary_little_of_boundary_points
    (wall_patch_weak_little_of_normalized
      (normalized_wall_patch_weak_little_of_cap_sequence
        (normalized_little_wall_cap_sequence_of_inputs smoothCapRegularity_input
          Lemma05CurvedApriori.curved_apriori_boundary_holder)))

end DropFormation.Manuscript.AppA.Lemma05WeakApprox

namespace DropFormation.Manuscript.AppA.Lemma05

open MeasureTheory Metric Set
open Lemma05Statement Lemma05LittleHolderLocal

private theorem localStatement_of_inputs (hWeak : BoundaryWeakApproxInput)
    (hLittle : CurvedAprioriBoundaryLittleInput) : localStatement := by
  intro η β hη hβ₀ hβ₁ k r R K hr hrR
  obtain ⟨C_i, hCi, hInterior⟩ :=
    Lemma05InteriorSchauder.localStatement_interior η β hη hβ₀ hβ₁ k r R K hr hrR
  obtain ⟨C_b, _, hBoundary⟩ :=
    localStatement_boundary_of_inputs hWeak hLittle η β hη hβ₀ hβ₁ k r R K hr hrR
  refine ⟨max C_i C_b, hCi.trans (le_max_left _ _), ?_⟩
  intro U c χ u G p f Φ d b Bf BΦ Bd Bb hSol hf hΦ hd hb
  have hBf : 0 ≤ Bf := by
    cases k with
    | zero => exact hf.1
    | succ k => exact holderBudget_nonneg hf.choose_spec
  have hBΦ : 0 ≤ BΦ := holderBudget_nonneg hΦ.choose_spec
  have hBd : 0 ≤ Bd := holderBudget_nonneg hd.choose_spec
  have hBb : 0 ≤ Bb := by
    cases χ with
    | interior _ => exact hb
    | boundary _ => exact holderBudget_nonneg hb.choose_spec
  have hu : 0 ≤ l2Norm (U ∩ ball c R) u := ENNReal.toReal_nonneg
  have hp : 0 ≤ l2Norm (U ∩ ball c R) p := ENNReal.toReal_nonneg
  have hData : 0 ≤ Bf + BΦ + Bd + Bb + l2Norm (U ∩ ball c R) u + l2Norm (U ∩ ball c R) p :=
    by positivity
  cases χ with
  | interior hBall =>
    obtain ⟨ur, pr, Bu, Bp, hur, hpr, hUr, hPr, hBound, hLittle⟩ :=
      hInterior U c hBall u G p f Φ d b Bf BΦ Bd Bb hSol hf hΦ hd hb
    exact ⟨ur, pr, Bu, Bp, hur, hpr, hUr, hPr,
      hBound.trans (mul_le_mul_of_nonneg_right (le_max_left C_i C_b) hData), hLittle⟩
  | boundary χ =>
    obtain ⟨ur, pr, Bu, Bp, hur, hpr, hUr, hPr, hBound, hLittle⟩ :=
      hBoundary U c χ u G p f Φ d b Bf BΦ Bd Bb hSol hf hΦ hd hb
    exact ⟨ur, pr, Bu, Bp, hur, hpr, hUr, hPr,
      hBound.trans (mul_le_mul_of_nonneg_right (le_max_right C_i C_b) hData), hLittle⟩

/-- The localized quantitative and little Hölder Stokes estimates of Lemma A.5. -/
theorem localStatement_result : localStatement :=
  localStatement_of_inputs Lemma05WeakApprox.weak_approx_boundary_holder
    Lemma05WeakApprox.curved_apriori_boundary_little

/-- Lemma A.5 in its exact local and periodic-tube forms. -/
theorem result : statement :=
  ⟨Lemma05TubeCover.tubeStatement_of_local localStatement_result, localStatement_result⟩

end DropFormation.Manuscript.AppA.Lemma05
