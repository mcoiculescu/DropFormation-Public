import DropFormation.Manuscript.AppB.Lemma01PatchAssembly
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Compactness.Lindelof

/-!
# Assembling representatives of a weak field in Lemma B.1

Each local closed jet comes from a representative of the same almost-everywhere
field. A measure positive on nonempty open sets gives pointwise agreement on
open overlaps. A countable subcover gives the almost-everywhere equality for
the representative assembled over the whole slab.
-/

namespace DropFormation.Manuscript.AppB.Lemma01PatchRepresentatives

open Filter MeasureTheory Set
open scoped Topology

noncomputable section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

private def patchRepresentative {U : Set E} {k : ℕ} {R : ℝ} {v : closure U → E → F}
    (f : E → F) (J : ∀ c : closure U, ClosedPatchJets (U ∩ Metric.ball (c : E) R) (v c) k)
    (x : E) : F := by
  classical
  exact if hx : x ∈ closure U then (J ⟨x, hx⟩).value x else f x

variable [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
  {μ : Measure E} [μ.IsOpenPosMeasure]

/-- The assembled representative retains the local jets and the global Hölder bound. -/
theorem exists_glued_closedPatchRepresentative {U : Set E} {k : ℕ} {R β H : ℝ} {M : ℕ → ℝ}
    {f : E → F} {v : closure U → E → F} (hU : IsOpen U) (hR : 0 < R) (hβ : 0 ≤ β)
    (J : ∀ c : closure U, ClosedPatchJets (U ∩ Metric.ball (c : E) R) (v c) k)
    (hAe : ∀ c : closure U, v c =ᵐ[μ.restrict (U ∩ Metric.ball (c : E) R)] f)
    (hM : ∀ j ≤ k, 0 ≤ M j) (hH : 0 ≤ H) (hBound : ∀ c, (J c).HolderBound β M H) :
    ∃ (g : E → F) (K : ClosedPatchJets U g k), g =ᵐ[μ.restrict U] f ∧
      K.HolderBound β M (max H (2 * M k / R ^ β)) ∧
      (∀ c : closure U, EqOn g (v c) (U ∩ Metric.ball (c : E) R)) ∧
      (∀ (c : closure U) j, j ≤ k →
        EqOn (K.jet j) ((J c).jet j) (closure (U ∩ Metric.ball (c : E) R))) ∧
      EqOn g K.value (closure U) := by
  let P (c : closure U) := U ∩ Metric.ball (c : E) R
  let g := patchRepresentative f J
  have hOpen (c : closure U) : IsOpen (P c) := hU.inter Metric.isOpen_ball
  have hOverlap (c d : closure U) : EqOn (v c) (v d) (P c ∩ P d) := by
    have hc : v c =ᵐ[μ.restrict (P c ∩ P d)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hAe c)
    have hd : v d =ᵐ[μ.restrict (P c ∩ P d)] f :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hAe d)
    exact Measure.eqOn_open_of_ae_eq (hc.trans hd.symm) ((hOpen c).inter (hOpen d))
      ((J c).contDiffOn.continuousOn.mono inter_subset_left)
      ((J d).contDiffOn.continuousOn.mono inter_subset_right)
  have hLocal (c : closure U) : EqOn g (v c) (P c) := by
    intro x hx
    have hxU : x ∈ U := hx.1
    have hxClosure : x ∈ closure U := subset_closure hxU
    have hxPatch : x ∈ P ⟨x, hxClosure⟩ := ⟨hxU, Metric.mem_ball_self hR⟩
    have hgx : g x = (J ⟨x, hxClosure⟩).value x := by
      classical
      simp only [g, patchRepresentative, dite_eq_left hxClosure]
    exact hgx.trans (((J ⟨x, hxClosure⟩).value_eq hxPatch).trans (hOverlap ⟨x, hxClosure⟩ c ⟨hxPatch, hx⟩))
  have hCover : U ⊆ ⋃ c, P c := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, subset_closure hx⟩, hx, Metric.mem_ball_self hR⟩
  obtain ⟨S, hS, hSub⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover P hOpen hCover
  have hgAe : g =ᵐ[μ.restrict U] f := by
    apply ae_restrict_of_ae_restrict_of_subset hSub
    exact (ae_eq_restrict_biUnion_iff P hS g f).2 fun c _ =>
      ((hLocal c).aeEq_restrict (hOpen c).measurableSet).trans (hAe c)
  let J' (c : closure U) : ClosedPatchJets (P c) g k := (J c).transfer (hLocal c).symm
  have hJ' (c : closure U) : (J' c).HolderBound β M H :=
    ⟨(hBound c).M_nonneg, (hBound c).H_nonneg, (hBound c).jet_le, (hBound c).increment_le⟩
  let K := Lemma01PatchAssembly.glueClosedPatchJets hU hR J'
  have hJets (c : closure U) (j : ℕ) (hj : j ≤ k) :
      EqOn (K.jet j) ((J c).jet j) (closure (P c)) := by
    intro x hx
    exact Lemma01PatchAssembly.glueClosedPatchJets_jet_eq hU hR J' c hj hx
  refine ⟨g, K, hgAe,
    Lemma01PatchAssembly.glueClosedPatchJets_holderBound hU hR hβ J' hM hH hJ', hLocal, hJets, ?_⟩
  intro x hx
  have hxPatch : x ∈ closure (P ⟨x, hx⟩) :=
    Metric.isOpen_ball.closure_inter ⟨hx, Metric.mem_ball_self hR⟩
  have hgx : g x = (J ⟨x, hx⟩).value x := by
    classical
    simp only [g, patchRepresentative, dite_eq_left hx]
  exact hgx.trans (congrArg (fun T : SpatialJet E F 0 => T Fin.elim0)
    (hJets ⟨x, hx⟩ 0 (Nat.zero_le k) hxPatch)).symm

/-- Local almost-everywhere representatives suffice for a single global representative. -/
theorem exists_closedPatchRepresentative_of_local {U : Set E} {k : ℕ} {R β H : ℝ} {M : ℕ → ℝ}
    {f : E → F} (hU : IsOpen U) (hR : 0 < R) (hβ : 0 ≤ β)
    (hM : ∀ j ≤ k, 0 ≤ M j) (hH : 0 ≤ H)
    (hLocal : ∀ c : closure U, ∃ (v : E → F) (J : ClosedPatchJets (U ∩ Metric.ball (c : E) R) v k),
      v =ᵐ[μ.restrict (U ∩ Metric.ball (c : E) R)] f ∧ J.HolderBound β M H) :
    ∃ (g : E → F) (K : ClosedPatchJets U g k), g =ᵐ[μ.restrict U] f ∧
      K.HolderBound β M (max H (2 * M k / R ^ β)) ∧ EqOn g K.value (closure U) := by
  choose v J hv using hLocal
  obtain ⟨g, K, hg, hBound, _, _, hValue⟩ := exists_glued_closedPatchRepresentative hU hR hβ J
    (fun c => (hv c).1) hM hH (fun c => (hv c).2)
  exact ⟨g, K, hg, hBound, hValue⟩

end

end DropFormation.Manuscript.AppB.Lemma01PatchRepresentatives
