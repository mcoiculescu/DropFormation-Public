import DropFormation.Manuscript.AppA.Lemma01PiolaCommute
import DropFormation.Manuscript.AppA.Lemma02DivergenceAdapter
import DropFormation.Manuscript.AppA.Lemma02WeakH1Closed
import DropFormation.Manuscript.AppA.Lemma05NormalWeakShear

/-!
# The first Korn estimate on the caps of Lemma A.5

On the chart image of a fixed convex cap, the bounded mean-zero Piola
lift supplies the divergence tests in Lemma A.2. The same argument uses
the convex-domain lift directly on an undeformed interior cap.
-/

namespace DropFormation.Manuscript.AppA.Lemma05CapFirstKorn

open Bornology MeasureTheory Set
open Lemma01DivergenceInverse Lemma01LiftExtension Lemma01MeanZeroInverse
open Lemma01Piola Lemma01PiolaCommute Lemma01ZeroTraceGraph
open Lemma02DivergenceAdapter Lemma02WeakH1Closed Lemma02WeakKorn Lemma02ZeroTrace
open Lemma05NormalShear
open scoped ContDiff ENNReal

/-- The bounded zero-trace inverse on the chart image, for sources of integral zero. -/
theorem exists_chartCap_meanZeroDivergenceLift (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U) :
    ∃ hVb : IsBounded (F '' U),
      ∃ B : meanZeroL2 (F '' U) hVb →L[ℝ] zeroTraceGraph (F '' U),
        ∀ q, restrictedDivergence (F '' U) (B q) = (q : ScalarLp (F '' U)) := by
  have hK : IsCompact (closure U) := hUb.isCompact_closure
  have hVb : IsBounded (F '' U) :=
    (hK.image F.continuous).isBounded.subset (image_mono subset_closure)
  have hJ : Continuous (jacobian F) := (contDiff_jacobian F hF hI).continuous
  obtain ⟨x, _, hMax⟩ := hK.exists_isMaxOn (hUne.mono subset_closure) hJ.continuousOn
  have hUpper (y : Cartesian) (hy : y ∈ U) : jacobian F y ≤ jacobian F x :=
    hMax (subset_closure hy)
  obtain ⟨B, hB⟩ := exists_convex_meanZeroDivergenceLift hU hUb hUne hConv
  obtain ⟨B', hB'⟩ := exists_cutDomain_meanZeroDivergenceLift F hF hI hU hUb hK hUne hVb
    (abs_nonneg _) hUpper B hB
  exact ⟨hVb, B', hB'⟩

/-- The Frobenius gradient norm of the lift bounds the divergence tests of Lemma A.2. -/
theorem exists_firstKorn_of_meanZeroDivergenceLift {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hΩb : IsBounded Ω) (hΩne : Ω.Nonempty)
    (B : meanZeroL2 Ω hΩb →L[ℝ] zeroTraceGraph Ω)
    (hB : ∀ q, restrictedDivergence Ω (B q) = (q : ScalarLp Ω)) :
    ∃ C > 0, ∀ v : VelocityJets Ω,
      ‖v.val.1‖ + ‖v.val.2‖ ≤ C * (‖strainLp Ω v.val.2‖ + ‖v.val.1‖) := by
  let : IsFiniteMeasure ((volume : Measure Cartesian).restrict Ω) :=
    isFiniteMeasure_restrict.mpr hΩb.measure_lt_top.ne
  let G := (gradientComponent Ω).comp B
  have hGrad (q : meanZeroL2 Ω hΩb) : ‖gradientComponent Ω (B q)‖ ≤ ‖G‖ * ‖q‖ :=
    G.le_opNorm q
  have hLift : HasZeroTraceDivergenceLift Ω ‖G‖ :=
    hasZeroTraceDivergenceLift_of_restricted_inverse hΩ hΩb B hB hGrad
  obtain ⟨C, hC, hKorn⟩ := exists_weak_korn_constant hΩ hΩne (norm_nonneg G) hLift
  refine ⟨C, hC, fun v => ?_⟩
  simpa only [Lp.toLp_coeFn] using
    hKorn v.property (Lp.memLp v.val.1) (Lp.memLp v.val.2)

/-- The first Korn estimate on an undeformed interior cap. -/
theorem exists_convexCap_firstKorn {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U) :
    ∃ C > 0, ∀ v : VelocityJets U,
      ‖v.val.1‖ + ‖v.val.2‖ ≤ C * (‖strainLp U v.val.2‖ + ‖v.val.1‖) := by
  obtain ⟨B, hB⟩ := exists_convex_meanZeroDivergenceLift hU hUb hUne hConv
  exact exists_firstKorn_of_meanZeroDivergenceLift hU hUb hUne B hB

/-- The first Korn estimate on the physical image of a fixed convex cap. -/
theorem exists_chartCap_firstKorn (F : Cartesian ≃ₜ Cartesian)
    (hF : ContDiff ℝ 2 F) (hI : ContDiff ℝ 1 F.symm) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U) :
    ∃ C > 0, ∀ v : VelocityJets (F '' U),
      ‖v.val.1‖ + ‖v.val.2‖ ≤ C * (‖strainLp (F '' U) v.val.2‖ + ‖v.val.1‖) := by
  obtain ⟨hVb, B, hB⟩ := exists_chartCap_meanZeroDivergenceLift F hF hI hU hUb hUne hConv
  exact exists_firstKorn_of_meanZeroDivergenceLift (F.isOpenMap U hU) hVb (hUne.image F) B hB

/-- The first Korn estimate for the Cartesian graph shear of the boundary cap. -/
theorem exists_shearedCap_firstKorn {a : Transverse → ℝ}
    (ha : ContDiff ℝ (⊤ : ℕ∞) a) {U : Set Cartesian}
    (hU : IsOpen U) (hUb : IsBounded U) (hUne : U.Nonempty) (hConv : Convex ℝ U) :
    ∃ C > 0, ∀ v : VelocityJets (shear a '' U),
      ‖v.val.1‖ + ‖v.val.2‖ ≤ C * (‖strainLp (shear a '' U) v.val.2‖ + ‖v.val.1‖) := by
  refine exists_chartCap_firstKorn (shearHomeomorph ha) ?_ ?_ hU hUb hUne hConv
  · exact contDiff_shear (ha.of_le (by simp))
  · exact contDiff_unshear (ha.of_le (by simp))

end DropFormation.Manuscript.AppA.Lemma05CapFirstKorn
