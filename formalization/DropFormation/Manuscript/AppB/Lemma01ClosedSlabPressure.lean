import DropFormation.Manuscript.AppB.Lemma01PhysicalPressure
import DropFormation.Manuscript.AppB.Lemma01ProfileHolder

/-!
# The unit-slab pressure estimate for closed-profile jets

The two profiles agree on the open axial interval, so their slab and
lateral geometry give the same volume and boundary terms in the estimate.
-/

namespace DropFormation.Manuscript.AppB.Lemma01ClosedSlabPressure

open Filter MeasureTheory Set
open AppC.Lemma02Stress
open Lemma01LateralMeasure Lemma01PhysicalPressure Lemma01PolarAverage
open Lemma01ProfileHolder Lemma01WeakSymmetry ScreenedPressureSlab
open scoped InnerProductSpace Topology

noncomputable section

private theorem lateralAreaDensity_eq {a : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hEq : EqOn h₁ h₂ (Ioo (-a) a)) {z : ℝ} (hz : z ∈ Ioo (-a) a) :
    lateralAreaDensity h₁ z = lateralAreaDensity h₂ z := by
  have hNear : h₁ =ᶠ[𝓝 z] h₂ := eventually_of_mem (isOpen_Ioo.mem_nhds hz) fun _ hx => hEq hx
  simp only [lateralAreaDensity, hEq hz, hNear.deriv_eq]

/-- Agreeing profiles give the same physical lateral measure on the open slab. -/
theorem lateralMeasure_congr {a : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hEq : EqOn h₁ h₂ (Ioo (-a) a)) : lateralMeasure h₁ a = lateralMeasure h₂ a := by
  have hAxial : lateralAxialMeasure h₁ a = lateralAxialMeasure h₂ a := by
    unfold lateralAxialMeasure
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with z hz
    rw [lateralAreaDensity_eq hEq hz]
  simp only [lateralMeasure, hAxial]

/-- The actual lateral traction pairing depends only on the profile on the open slab. -/
theorem lateralPairing_congr {a : ℝ} {h₁ h₂ : ℝ → ℝ}
    (hEq : EqOn h₁ h₂ (Ioo (-a) a)) (v : Cartesian → Cartesian) (g : Real.Angle → ℝ → Cartesian) :
    lateralPairing h₁ a v g = lateralPairing h₂ a v g := by
  unfold lateralPairing
  apply setIntegral_congr_fun measurableSet_Ioo
  intro z hz
  have hWall (θ : Real.Angle) : wallPoint h₁ θ z = wallPoint h₂ θ z := by
    simp only [wallPoint, hEq hz]
  simp only [lateralAreaDensity_eq hEq hz, hWall]

/-- The profile and its first two derivatives are needed only on the closed slab. -/
theorem exists_uniform_closed_slab_pressure (K : ℝ) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {h : ℝ → ℝ} {k : ℕ} {β H : ℝ} {M : ℕ → ℝ}
      (J : ClosedPatchJets (Ioo (-1 : ℝ) 1) h k), 2 ≤ k →
      J.HolderBound β M H → J.holderNorm β ≤ K →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      ∀ {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
        {F : Cartesian → Cartesian} {g : Real.Angle → ℝ → Cartesian},
      MemLp p 2 (volume.restrict (unitSlab h 1)) →
      MemLp A 2 (volume.restrict (unitSlab h 1)) →
      MemLp Φ 2 (volume.restrict (unitSlab h 1)) →
      MemLp F 2 (volume.restrict (unitSlab h 1)) →
      MemLp (fun q : ℝ × Real.Angle => g q.2 q.1) 2 (lateralMeasure h 1) →
      (∀ v : Cartesian → Cartesian, ContDiff ℝ 1 v → AxiallySupportedTest v →
        SlabWeakIdentity h 1 (fun x => stress 1 (p x) (A x)) Φ F g v) →
      Real.sqrt (∫ x in unitSlab h 1, p x ^ 2) ≤ C *
        (Real.sqrt (∫ x in unitSlab h 1, strainDensity (A x)) +
          Real.sqrt (∫ x in unitSlab h 1, gradientDensity (Φ x)) +
          Real.sqrt (∫ x in unitSlab h 1, ‖F x‖ ^ 2) +
          Real.sqrt (∫ q : ℝ × Real.Angle, ‖g q.2 q.1‖ ^ 2 ∂lateralMeasure h 1)) := by
  obtain ⟨C, hC, hPressure⟩ := exists_uniform_physical_pressure K hK
  refine ⟨C, hC, ?_⟩
  intro h k β H M J hk hJ hNorm hHeight p A Φ F g hp hA hΦ hF hg hWeak
  obtain ⟨hExt, hExtReg, hExtPos, hEq, hDomain, hExtHeight, hDeriv⟩ :=
    exists_bounded_positive_profileExtension (J := J) hk hJ hNorm hHeight
  have hWall : lateralMeasure hExt 1 = lateralMeasure h 1 := lateralMeasure_congr hEq
  have hpExt : MemLp p 2 (volume.restrict (unitSlab hExt 1)) := by rwa [hDomain]
  have hAExt : MemLp A 2 (volume.restrict (unitSlab hExt 1)) := by rwa [hDomain]
  have hΦExt : MemLp Φ 2 (volume.restrict (unitSlab hExt 1)) := by rwa [hDomain]
  have hFExt : MemLp F 2 (volume.restrict (unitSlab hExt 1)) := by rwa [hDomain]
  have hgExt : MemLp (fun q : ℝ × Real.Angle => g q.2 q.1) 2 (lateralMeasure hExt 1) := by rwa [hWall]
  have hWeakExt (v : Cartesian → Cartesian) (hv : ContDiff ℝ 1 v) (hvSupport : AxiallySupportedTest v) :
      SlabWeakIdentity hExt 1 (fun x => stress 1 (p x) (A x)) Φ F g v := by
    simpa only [SlabWeakIdentity, hDomain, lateralPairing_congr hEq v g] using hWeak v hv hvSupport
  have hResult := hPressure hExtReg hExtPos hExtHeight (fun z hz => (hDeriv z hz).1)
    (fun z hz => (hDeriv z hz).2) (p := p) (A := A) (Φ := Φ) (F := F) (g := g)
    hpExt hAExt hΦExt hFExt hgExt hWeakExt
  simpa only [hDomain, hWall] using hResult

end

end DropFormation.Manuscript.AppB.Lemma01ClosedSlabPressure
