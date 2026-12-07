import DropFormation.Manuscript.AppC.Lemma02TubeDecay
import DropFormation.Manuscript.AppC.Lemma03PhysicalWeakTests
import DropFormation.Manuscript.AppC.Lemma03StressAverage
import DropFormation.Manuscript.AppC.Lemma03WeakTestEndExtension

/-!
# Homogeneous traction on end-supported tests

Extend an end-supported slab test to the tube and average it under `O(2)`.
The stress pairing is invariant under averaging. The averaged weak jet may
be normalized axially without changing its derivative.
-/

namespace DropFormation.Manuscript.AppC.Lemma03EndSupportedTraction

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace (ScalarLp divergenceLp)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr)
open AppB.Lemma01VectorAverage (orthogonalAverage orthogonalAverage_rotation orthogonalAverage_reflection)
open AppB.ScreenedPressureSlab (unitSlab)
open AppB.Lemma01MeanSubtraction (unitSlab_volume_pos_lt_top)
open Lemma02RampCancellation Lemma02Stress Lemma02TubeDecay
open Lemma03EnergyGauge Lemma03GlobalKorn Lemma03InvariantPressure Lemma03PhysicalStrainSpace
open Lemma03PhysicalWeakTests Lemma03StrainRange Lemma03StressAverage Lemma03TubeAverage
open Lemma03WeakTestEndExtension
open Prop01GraphChange (graphTube)
open scoped ENNReal InnerProductSpace

noncomputable section

/-- Equal normalized test pairings give homogeneous traction for the difference on every slab. -/
theorem endSupportedWeakTraction_of_equal_energy_pairings {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h)
    (hLo : ∀ z, (9 / 10 : ℝ) ≤ h z) (hUp : ∀ z, h z ≤ 11 / 10)
    {hFinite : volume (unitSlab h 1) < ∞} (u u' : TubeRep h hh.continuous hFinite)
    (p p' : invariantScalars hh.continuous)
    (hEquation : ∀ w : TubeRep h hh.continuous hFinite,
      2 * ⟪strainCoordinates (graphTube h) u.gradient, strainCoordinates (graphTube h) w.gradient⟫_ℝ -
        ⟪(p : ScalarLp (graphTube h)), divergenceLp (graphTube h) w.gradient⟫_ℝ =
      2 * ⟪strainCoordinates (graphTube h) u'.gradient, strainCoordinates (graphTube h) w.gradient⟫_ℝ -
        ⟪(p' : ScalarLp (graphTube h)), divergenceLp (graphTube h) w.gradient⟫_ℝ)
    (a b : ℝ) : EndSupportedWeakTraction (rampSlab h (Icc a b)) a b
      (fun x => (p : ScalarLp (graphTube h)) x - (p' : ScalarLp (graphTube h)) x)
      (fun x => u.gradient x - u'.gradient x) := by
  intro φ B hDeriv hφ hB hEnds
  obtain ⟨D, hφTube, hDerivTube, hD⟩ := exists_gradientLp_of_endSupported_test hh.continuous hDeriv hφ hB hEnds
  have hPos : 0 < volume (unitSlab h 1) := (unitSlab_volume_pos_lt_top (h := h) (a := 1)
    (by norm_num) (by norm_num) (fun z _ => hLo z) (fun z _ => hUp z)).1
  have hSlabFinite (n : ℕ) : volume (unitSlab h ((n : ℝ) + 1)) < ∞ :=
    unitSlab_measure_lt_top_of_bounded_height (by positivity) (by norm_num) hUp
  let Ω := graphTube h
  let hc := hh.continuous
  let T := tensorAverageCLM hc hSlabFinite D
  have hAvgWeak : WeakDerivative volume Ω (orthogonalAverage φ) T :=
    weakDerivative_congr (weakDerivative_orthogonalAverage_tube hc hSlabFinite hφTube hDerivTube)
      EventuallyEq.rfl (tensorAverageCLM_ae hc hSlabFinite D).symm
  have hCutFinite (n : ℕ) : volume (Lemma03Exhaustion.centeredCut Ω n) < ∞ := by
    rw [centeredCut_graphTube]
    exact hSlabFinite n
  obtain ⟨w, hwD, _⟩ := exists_energyRep_of_equivariant_weakDerivative hc hFinite hPos hCutFinite
    (memLp_orthogonalAverage_tube hc hφTube) hAvgWeak
    (fun θ => Eventually.of_forall (orthogonalAverage_rotation φ θ))
    (Eventually.of_forall (orthogonalAverage_reflection φ))
  let W := u.add (u'.smul (-1))
  let q := p - p'
  have hGrad : W.gradient = u.gradient - u'.gradient := by
    simp only [W, EnergyRep.add, EnergyRep.smul, neg_one_smul, sub_eq_add_neg]
  have hPress : (q : ScalarLp Ω) = (p : ScalarLp Ω) - (p' : ScalarLp Ω) := rfl
  have hAverageEnergy :
      (∫ x in Ω, frobeniusPairing (stress 1 ((q : ScalarLp Ω) x) (W.gradient x)) (T x)) = 0 := by
    rw [integral_stress_pairing_eq_energy, ← hwD, hGrad, hPress]
    simp only [map_sub, inner_sub_left]
    linarith only [hEquation w]
  have hEq : (∫ x in Ω, frobeniusPairing (stress 1 ((q : ScalarLp Ω) x) (W.gradient x)) (D x)) = 0 :=
    (integral_stress_tensorAverageCLM_eq hc hFinite hSlabFinite W q D).symm.trans hAverageEnergy
  have hGradAE : W.gradient =ᵐ[volume.restrict Ω] fun x => u.gradient x - u'.gradient x := by
    rw [hGrad]
    exact Lp.coeFn_sub _ _
  have hPressAE : (q : ScalarLp Ω) =ᵐ[volume.restrict Ω] fun x =>
      (p : ScalarLp Ω) x - (p' : ScalarLp Ω) x := by
    rw [hPress]
    exact Lp.coeFn_sub _ _
  let f (x : Cartesian) := frobeniusPairing
    (stress 1 ((p : ScalarLp Ω) x - (p' : ScalarLp Ω) x) (u.gradient x - u'.gradient x)) (B x)
  have hF : (∫ x in Ω, f x) = 0 := by
    refine (integral_congr_ae ?_).trans hEq
    filter_upwards [hGradAE, hPressAE, hD] with x hx hpx hBx
    rw [hx, hpx, hBx]
  obtain ⟨K, _, hKBand, hZero⟩ := hEnds
  have hZeroPair (x : Cartesian) (hx : x 2 ∉ K) : f x = 0 := by
    simp only [f, (hZero x hx).2, frobeniusPairing, zero_apply, inner_zero_right,
      Finset.sum_const_zero]
  exact (integral_graphTube_eq_rampSlab_of_endSupport hh.continuous hKBand hZeroPair).symm.trans hF

end

end DropFormation.Manuscript.AppC.Lemma03EndSupportedTraction
