import DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Support of the closed zero-trace jet in Lemma A.1

The field and gradient of each test jet vanish outside the domain.
Restriction to the complement is continuous on both components, so this
vanishing persists in the closed graph.
-/

namespace DropFormation.Manuscript.AppA.Lemma01JetSupport

open MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph

noncomputable section

private theorem ae_eq_zero_compl_of_testJet {Ω : Set Cartesian}
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (P : SobolevJet →L[ℝ] Lp F 2 (volume : Measure Cartesian))
    (hTest : ∀ u : zeroTraceTestFields Ω,
      ⇑(P (testJetLinear Ω u)) =ᵐ[volume.restrict Ωᶜ] (0 : Cartesian → F))
    (w : zeroTraceGraph Ω) :
    ⇑(P (w : SobolevJet)) =ᵐ[volume.restrict Ωᶜ] (0 : Cartesian → F) := by
  let R := LpToLpRestrictCLM Cartesian F ℝ volume 2 Ωᶜ
  let L := R.comp P
  have hCoe (f : Lp F 2 (volume : Measure Cartesian)) :
      ⇑(R f) =ᵐ[volume.restrict Ωᶜ] ⇑f := LpToLpRestrictCLM_coeFn ℝ Ωᶜ f
  have hRange : (LinearMap.range (testJetLinear Ω) : Set SobolevJet) ⊆ (L.ker : Set SobolevJet) := by
    rintro _ ⟨u, rfl⟩
    change R (P (testJetLinear Ω u)) = 0
    exact Lp.ext ((hCoe _).trans
      ((hTest u).trans (Lp.coeFn_zero F 2 (volume.restrict Ωᶜ)).symm))
  have hZero : R (P (w : SobolevJet)) = 0 := closure_minimal hRange L.isClosed_ker w.property
  have h := hCoe (P (w : SobolevJet))
  rw [hZero] at h
  exact h.symm.trans (Lp.coeFn_zero F 2 (volume.restrict Ωᶜ))

/-- The field of a closed zero-trace jet vanishes almost everywhere outside the domain. -/
theorem zeroTraceGraph_fst_ae_eq_zero_compl {Ω : Set Cartesian}
    (hΩ : MeasurableSet Ω) (w : zeroTraceGraph Ω) :
    ⇑((w : SobolevJet).fst) =ᵐ[volume.restrict Ωᶜ] (0 : Cartesian → Cartesian) := by
  refine ae_eq_zero_compl_of_testJet (WithLp.fstL 2 ℝ _ _) ?_ w
  intro u
  change ⇑((testJet u u.property.1 u.property.2.1).fst) =ᵐ[volume.restrict Ωᶜ]
    (0 : Cartesian → Cartesian)
  rw [testJet_fst]
  refine ((memLp_testField u.property.1 u.property.2.1).coeFn_toLp.restrict).trans ?_
  filter_upwards [ae_restrict_mem hΩ.compl] with x hx
  exact image_eq_zero_of_notMem_tsupport (fun ht ↦ hx (u.property.2.2 ht))

/-- The gradient of a closed zero-trace jet vanishes almost everywhere outside the domain. -/
theorem zeroTraceGraph_snd_ae_eq_zero_compl {Ω : Set Cartesian}
    (hΩ : MeasurableSet Ω) (w : zeroTraceGraph Ω) :
    ⇑((w : SobolevJet).snd) =ᵐ[volume.restrict Ωᶜ] (0 : Cartesian → FrobeniusGradient) := by
  refine ae_eq_zero_compl_of_testJet (WithLp.sndL 2 ℝ _ _) ?_ w
  intro u
  change ⇑((testJet u u.property.1 u.property.2.1).snd) =ᵐ[volume.restrict Ωᶜ]
    (0 : Cartesian → FrobeniusGradient)
  rw [testJet_snd]
  refine ((memLp_testGradient u.property.1 u.property.2.1).coeFn_toLp.restrict).trans ?_
  filter_upwards [ae_restrict_mem hΩ.compl] with x hx
  exact image_eq_zero_of_notMem_tsupport
    (fun ht ↦ hx (u.property.2.2 (tsupport_gradientEntries_subset u ht)))

end

end DropFormation.Manuscript.AppA.Lemma01JetSupport
