import DropFormation.Manuscript.AppA.Lemma01MeanZeroDensity
import DropFormation.Manuscript.AppA.Lemma02ZeroTrace
import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppC.Lemma02RampCancellation
import DropFormation.Manuscript.AppC.Prop01GraphChange
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Extension of end-supported tests to the infinite tube

The test and its weak gradient vanish outside a compact axial set in
the interior of the slab. A smooth cutoff on the compact support of
each distribution test transfers the integration by parts to the tube.
-/

namespace DropFormation.Manuscript.AppC.Lemma03WeakTestEndExtension

open Filter MeasureTheory Set
open AppA.Lemma01MeanZeroDensity (exists_smooth_source_cutoff)
open AppA.Lemma02ZeroTrace (GradientLp)
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr)
open Lemma02RampCancellation (rampSlab measurableSet_rampSlab)
open Prop01GraphChange (graphTube isOpen_graphTube)
open scoped ContDiff Topology

private theorem rampSlab_subset_graphTube (h : ℝ → ℝ) (J : Set ℝ) :
    rampSlab h J ⊆ graphTube h := fun _ hx => hx.2

private theorem axial_notMem_of_notMem_rampSlab {h : ℝ → ℝ} {a b : ℝ} {K : Set ℝ}
    (hKBand : K ⊆ Ioo a b) {x : Cartesian}
    (hx : x ∈ graphTube h \ rampSlab h (Icc a b)) : x 2 ∉ K :=
  fun hk => hx.2 ⟨Ioo_subset_Icc_self (hKBand hk), hx.1⟩

/-- Axial support in the interior of the slab restricts the integral to the slab. -/
theorem integral_graphTube_eq_rampSlab_of_endSupport {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ} {K : Set ℝ}
    (hKBand : K ⊆ Ioo a b) {f : Cartesian → F} (hZero : ∀ x, x 2 ∉ K → f x = 0) :
    (∫ x in graphTube h, f x) = ∫ x in rampSlab h (Icc a b), f x := by
  apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (isOpen_graphTube hh).measurableSet
    (rampSlab_subset_graphTube h (Icc a b))
  exact fun x hx => hZero x (axial_notMem_of_notMem_rampSlab hKBand hx)

/-- The same field has finite square integral in the two domains. -/
theorem memLp_graphTube_of_endSupport {F : Type*} [NormedAddCommGroup F]
    {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ} {K : Set ℝ}
    (hKBand : K ⊆ Ioo a b) {f : Cartesian → F} (hZero : ∀ x, x 2 ∉ K → f x = 0)
    (hf : MemLp f 2 (volume.restrict (rampSlab h (Icc a b)))) :
    MemLp f 2 (volume.restrict (graphTube h)) := by
  let U := rampSlab h (Icc a b)
  have hIndicator : MemLp (U.indicator f) 2 (volume : Measure Cartesian) :=
    (memLp_indicator_iff_restrict (measurableSet_rampSlab hh.measurable measurableSet_Icc)).2 hf
  refine (hIndicator.mono_measure Measure.restrict_le_self).ae_eq ?_
  filter_upwards [ae_restrict_mem (isOpen_graphTube hh).measurableSet] with x hx
  by_cases hIn : x ∈ U
  · exact indicator_of_mem hIn _
  · rw [indicator_of_notMem hIn, hZero x (axial_notMem_of_notMem_rampSlab hKBand ⟨hx, hIn⟩)]

/-- A test vanishing with its gradient away from the slab interior is a weak test on the tube. -/
theorem weakDerivative_graphTube_of_endSupport {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ}
    {K : Set ℝ} (hK : IsCompact K) (hKBand : K ⊆ Ioo a b)
    {u : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hZero : ∀ x, x 2 ∉ K → u x = 0 ∧ D x = 0)
    (hWeak : WeakDerivative volume (rampSlab h (Icc a b)) u D) :
    WeakDerivative volume (graphTube h) u D := by
  intro e ψ hψ hψK hψΩ
  let axial : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)
  let C := tsupport ψ ∩ axial ⁻¹' K
  let U := axial ⁻¹' Ioo a b
  have hCU : C ⊆ U := fun _ hx => hKBand hx.2
  have hC : IsCompact C := hψK.inter_right (hK.isClosed.preimage axial.continuous)
  have hU : IsOpen U := isOpen_Ioo.preimage axial.continuous
  obtain ⟨V, hV, _, hCV, hVU⟩ := exists_compact_closed_between hC hU hCU
  obtain ⟨χ, hχ, _, hχU, _, hχOne⟩ := exists_smooth_source_cutoff hV hU hVU
  have hSuppψ : tsupport (ψ * χ) ⊆ tsupport ψ := tsupport_mul_subset_left
  have hSuppχ : tsupport (ψ * χ) ⊆ tsupport χ := tsupport_mul_subset_right
  have hLocalSupport : tsupport (ψ * χ) ⊆ rampSlab h (Icc a b) := fun x hx =>
    ⟨Ioo_subset_Icc_self (hχU (hSuppχ hx)), hψΩ (hSuppψ hx)⟩
  have hAgree (x : Cartesian) :
      (fderiv ℝ (ψ * χ) x e • u x = fderiv ℝ ψ x e • u x) ∧
        ((ψ * χ) x • D x e = ψ x • D x e) := by
    by_cases hxK : x 2 ∈ K
    · by_cases hxψ : x ∈ tsupport ψ
      · have hxV : x ∈ interior V := hCV ⟨hxψ, hxK⟩
        have hNear : ψ * χ =ᶠ[𝓝 x] ψ :=
          Filter.eventually_of_mem (isOpen_interior.mem_nhds hxV) fun y hy => by
            have hyχ : χ y = 1 := hχOne (interior_subset hy)
            simp only [Pi.mul_apply, hyχ, mul_one]
        exact ⟨congrArg (fun A : Cartesian →L[ℝ] ℝ => A e • u x) (hNear.fderiv_eq),
          congrArg (fun r : ℝ => r • D x e) hNear.eq_of_nhds⟩
      · have hProd : x ∉ tsupport (ψ * χ) := fun hx => hxψ (hSuppψ hx)
        rw [fderiv_of_notMem_tsupport ℝ hProd, fderiv_of_notMem_tsupport ℝ hxψ,
          image_eq_zero_of_notMem_tsupport hProd, image_eq_zero_of_notMem_tsupport hxψ]
        exact ⟨rfl, rfl⟩
    · obtain ⟨hu, hD⟩ := hZero x hxK
      rw [hu, hD]
      simp only [zero_apply, smul_zero, and_self]
  have hLocal := hWeak e (ψ * χ) (hψ.mul hχ) hψK.mul_right hLocalSupport
  change (∫ x in rampSlab h (Icc a b), fderiv ℝ (ψ * χ) x e • u x) =
    -(∫ x in rampSlab h (Icc a b), (ψ * χ) x • D x e) at hLocal
  rw [integral_congr_ae (Eventually.of_forall fun x => (hAgree x).1),
    integral_congr_ae (Eventually.of_forall fun x => (hAgree x).2)] at hLocal
  change (∫ x in graphTube h, fderiv ℝ ψ x e • u x) = -(∫ x in graphTube h, ψ x • D x e)
  rw [integral_graphTube_eq_rampSlab_of_endSupport hh hKBand (f := fun x => fderiv ℝ ψ x e • u x)
      (fun x hx => by rw [(hZero x hx).1, smul_zero]),
    integral_graphTube_eq_rampSlab_of_endSupport hh hKBand (f := fun x => ψ x • D x e)
      (fun x hx => by rw [(hZero x hx).2, zero_apply, smul_zero])]
  exact hLocal

/-- The end-supported slab test yields a full-tube weak test and an L² gradient class. -/
theorem exists_gradientLp_of_endSupported_test {h : ℝ → ℝ} (hh : Continuous h) {a b : ℝ}
    {u : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume (rampSlab h (Icc a b)) u D)
    (hu : MemLp u 2 (volume.restrict (rampSlab h (Icc a b))))
    (hD : MemLp D 2 (volume.restrict (rampSlab h (Icc a b))))
    (hEnds : ∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ x, x 2 ∉ K → u x = 0 ∧ D x = 0) :
    ∃ E : GradientLp (graphTube h), MemLp u 2 (volume.restrict (graphTube h)) ∧
      WeakDerivative volume (graphTube h) u E ∧ E =ᵐ[volume.restrict (graphTube h)] D := by
  obtain ⟨K, hK, hKBand, hZero⟩ := hEnds
  have huTube := memLp_graphTube_of_endSupport hh hKBand (fun x hx => (hZero x hx).1) hu
  have hDTube := memLp_graphTube_of_endSupport hh hKBand (fun x hx => (hZero x hx).2) hD
  have hWeakTube := weakDerivative_graphTube_of_endSupport hh hK hKBand hZero hWeak
  exact ⟨hDTube.toLp D, huTube, weakDerivative_congr hWeakTube EventuallyEq.rfl
    hDTube.coeFn_toLp.symm, hDTube.coeFn_toLp⟩

end DropFormation.Manuscript.AppC.Lemma03WeakTestEndExtension
