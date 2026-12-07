import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppC.Lemma03ZeroTraceJet

/-!
# Tests through the ends of a corrected slab lift

The A.1 component is zero-extended with its weak gradient. The smooth
mean correction vanishes near the ends. Tests may therefore cross either
end plane without creating a boundary term.
-/

namespace DropFormation.Manuscript.AppC.Lemma03EndZeroTests

open Filter MeasureTheory Set
open AppA.Lemma01JetSupport AppA.Lemma01ZeroTraceGraph
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03EndExtension (weakDerivative_restrict)
open AppA.Lemma03PhysicalH1 (weakDerivative_add weakDerivative_const_smul)
open AppA.Lemma03WeakClosure (weakDerivative_fderiv)
open Lemma03ZeroTraceJet
open scoped ContDiff

private theorem restrict_ae_zero_to_complement {E : Type*} {S : Set Cartesian}
    (hS : MeasurableSet S) {f : Cartesian → E} {c : E}
    (h : f =ᵐ[volume.restrict Sᶜ] fun _ => c) :
    ∀ᵐ x : Cartesian, x ∉ S → f x = c :=
  (ae_restrict_iff' hS.compl).1 h

/-- Keep the integration by parts when a global test crosses a seam. -/
theorem correctedSlabLift_test {Ω U : Set Cartesian} (hΩ : MeasurableSet Ω) (hU : MeasurableSet U)
    (hSub : U ⊆ Ω) (w : zeroTraceGraph U) (m : ℝ) {v : Cartesian → Cartesian}
    (hv : ContDiff ℝ 1 v) (hv₂ : MemLp v 2 (volume.restrict Ω))
    (hD₂ : MemLp (fderiv ℝ v) 2 (volume.restrict Ω))
    (hOut : ∀ x ∈ Ω \ U, v x = 0 ∧ fderiv ℝ v x = 0)
    (e : Cartesian) {φ : Cartesian → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (hφK : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
    (∫ x in U, fderiv ℝ φ x e • ((w : SobolevJet).fst x + m • v x)) =
      -(∫ x in U, φ x • ((physicalGradient w) x + m • fderiv ℝ v x) e) := by
  let u := (w : SobolevJet).fst
  let A := physicalGradient w
  have hW : WeakDerivative volume Ω u A :=
    weakDerivative_restrict (subset_univ _) (weakDerivative_zeroTraceGraph w)
  have hV : WeakDerivative volume Ω v (fderiv ℝ v) := weakDerivative_fderiv hv
  have hC := weakDerivative_add hW (weakDerivative_const_smul hV m)
    ((Lp.memLp u).restrict Ω) (hv₂.const_smul m) ((Lp.memLp A).restrict Ω) (hD₂.const_smul m)
  have ha : ∀ᵐ x : Cartesian, x ∉ U → u x = 0 :=
    restrict_ae_zero_to_complement hU (zeroTraceGraph_fst_ae_eq_zero_compl hU w)
  have hb : ∀ᵐ x : Cartesian, x ∉ U → A x = 0 :=
    restrict_ae_zero_to_complement hU (physicalGradient_ae_eq_zero_compl hU w)
  have hL : ∀ᵐ x : Cartesian, x ∈ Ω \ U →
      fderiv ℝ φ x e • (u x + m • v x) = 0 := by
    filter_upwards [ha] with x hx hmem
    rw [hx hmem.2, (hOut x hmem).1, smul_zero, add_zero, smul_zero]
  have hR : ∀ᵐ x : Cartesian, x ∈ Ω \ U →
      φ x • (A x + m • fderiv ℝ v x) e = 0 := by
    filter_upwards [hb] with x hx hmem
    change φ x • (A x e + m • (fderiv ℝ v x e)) = 0
    rw [hx hmem.2, (hOut x hmem).2]
    change φ x • ((0 : Cartesian) + m • (0 : Cartesian)) = 0
    simp
  have hTest := hC e φ hφ hφK hφΩ
  change (∫ x in Ω, fderiv ℝ φ x e • (u x + m • v x)) =
    -(∫ x in Ω, φ x • (A x + m • fderiv ℝ v x) e) at hTest
  rw [setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.nullMeasurableSet hSub hL,
    setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ.nullMeasurableSet hSub hR] at hTest
  exact hTest

end DropFormation.Manuscript.AppC.Lemma03EndZeroTests
