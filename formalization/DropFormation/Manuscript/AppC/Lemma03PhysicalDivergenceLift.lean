import DropFormation.Manuscript.AppC.Lemma03FullLiftTests
import DropFormation.Manuscript.AppC.Lemma03GlobalSlabLift
import DropFormation.Manuscript.AppC.Lemma03TranslatedLift

/-!
# The physical divergence lift on the whole tube

Translate the corrected unit-slab lifts to the integer partition and sum
their disjoint contributions. The end-zero tests identify the assembled
gradient as the weak derivative of the assembled velocity.
-/

namespace DropFormation.Manuscript.AppC.Lemma03PhysicalDivergenceLift

open MeasureTheory Set
open AppA.Lemma02ZeroTrace (ScalarLp GradientLp divergenceLp)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppB.ScreenedPressureSlab (unitSlab)
open Lemma03FullLiftTests Lemma03GlobalSlabLift Lemma03SlabFullLift
open Lemma03SlabLiftGlue Lemma03SlabTranslate Lemma03TranslatedLift
open Prop01GraphChange (graphTube isOpen_graphTube)
open scoped ContDiff

noncomputable section

theorem exists_uniform_physicalDivergenceLift : ∃ C : ℝ, 0 ≤ C ∧ ∀ {h : ℝ → ℝ},
    ContDiff ℝ 1 h → (∀ z, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
    (∀ z, |deriv h z| ≤ 1 / 40) →
    let Ω := graphTube h
    ∃ U : ScalarLp Ω →L[ℝ] Lp Cartesian 2 (volume.restrict Ω),
      ∃ G : ScalarLp Ω →L[ℝ] GradientLp Ω,
        ‖U‖ ≤ C ∧ ‖G‖ ≤ C ∧ ∀ d,
          WeakDerivative volume Ω (U d) (G d) ∧ divergenceLp Ω (G d) = d := by
  obtain ⟨C, hC, hLocal⟩ := exists_uniform_fullSlabLift
  refine ⟨C, hC, ?_⟩
  intro h hh hRadius hSlope
  let Ω := graphTube h
  let S (i : ℤ) := unitSlab (translatedHeight h i) (1 / 2)
  have hΩ : MeasurableSet Ω := (isOpen_graphTube hh.continuous).measurableSet
  have hLocalTest (i : ℤ) :
      ∃ E : ScalarLp (S i) →L[ℝ] SlabJet (S i),
        ‖E‖ ≤ C ∧ Function.RightInverse E (slabDivergence (S i)) ∧
        ∀ (q : ScalarLp (S i)) (e : Cartesian) (ψ : Cartesian → ℝ),
          ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ →
          tsupport ψ ⊆ graphTube (translatedHeight h i) →
          (∫ x in S i, fderiv ℝ ψ x e • (E q).1 x) = -(∫ x in S i, ψ x • (E q).2 x e) := by
    have hi := contDiff_translatedHeight hh i
    have hRad (z : ℝ) : (9 / 10 : ℝ) ≤ translatedHeight h i z ∧ translatedHeight h i z ≤ 11 / 10 :=
      hRadius (slabCenter i + z)
    have hPos (z : ℝ) : 0 < translatedHeight h i z := by linarith only [(hRad z).1]
    have hSl (z : ℝ) : |deriv (translatedHeight h i) z| ≤ 1 / 40 := by
      rw [deriv_translatedHeight hh.differentiable_one]
      exact hSlope (slabCenter i + z)
    obtain ⟨hS, L, hV, hG, hMode, hRight, _, hNorm⟩ := hLocal hi hRad hSl
    refine ⟨_, hNorm, hRight, ?_⟩
    intro q e ψ hψ hψK hψΩ
    exact fullSlabLift_test hi hPos hS L hV hG hMode q e ψ hψ hψK hψΩ
  choose E hNorm hRight hTest using hLocalTest
  let B (i : ℤ) := translatedSlabLift hh.continuous i (E i)
  have hBnorm (i : ℤ) : ‖B i‖ ≤ C :=
    (norm_translatedSlabLift_le hh.continuous i (E i)).trans (hNorm i)
  have hBdiv (i : ℤ) : Function.RightInverse (B i) (slabDivergence (integerSlab Ω i)) :=
    slabDivergence_translatedSlabLift hh.continuous i (E i) (hRight i)
  have hBtest (i : ℤ) (q : ScalarLp (integerSlab Ω i)) (e : Cartesian) (φ : Cartesian → ℝ)
      (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hφK : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω) :
      (∫ x in integerSlab Ω i, fderiv ℝ φ x e • (B i q).1 x) =
        -(∫ x in integerSlab Ω i, φ x • (B i q).2 x e) :=
    translatedSlabLift_test hh.continuous i (E i) q (hTest i (slabPullback hh.continuous i q)) e φ hφ hφK hφΩ
  obtain ⟨U, G, hU, hG, hLift⟩ := exists_globalSlabLift hΩ B hC hBnorm hBdiv hBtest
  exact ⟨U, G, hU, hG, fun d => ⟨(hLift d).1, (hLift d).2.1⟩⟩

end

end DropFormation.Manuscript.AppC.Lemma03PhysicalDivergenceLift
