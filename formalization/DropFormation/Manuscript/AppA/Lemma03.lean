import DropFormation.Manuscript.AppA.Lemma03LocalBoundedTrace
import DropFormation.Manuscript.AppA.Lemma03PhysicalEndTrace
import DropFormation.Manuscript.AppA.Lemma03RadialEndTrace
import DropFormation.Manuscript.AppA.Lemma03TubeTrace

/-!
Lemma A.3. A fixed C¹ wall chart has a bounded H¹-to-L² trace.
The trace uses the graph surface measure and agrees with classical
restriction. The tube applications use continuation across the periodic
cut or tangential reflection after flattening a segment end.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma03

open Lemma03GraphChart Lemma03PhysicalH1 Lemma03WeakGraphTrace

abbrev TangentPlane := EuclideanSpace ℝ (Fin 2)

universe u

variable {F : Type u} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

/-- Bounded trace on the physical wall of a fixed C¹ graph chart. -/
theorem at_graph_chart (μ : Measure TangentPlane) [μ.IsAddHaarMeasure]
    {O K : Set TangentPlane} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {g : TangentPlane → ℝ} (hg : ContDiffOn ℝ 1 g O) {L : ℝ} (hL : 0 ≤ L)
    {P S : Set (TangentPlane × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hPK : ∀ p ∈ P, p.1 ∈ K) (hPinner : ∀ p ∈ P, p.2 < g p.1 + L)
    (hS : IsCompact S) (hSP : S ⊆ P) :
    let Ω := graphPatch g P
    let W := {x : TangentPlane | (x, g x) ∈ S}
    let ρ := (graphSurfaceMeasure μ (fderiv ℝ g)).restrict W
    let ν := (μ.prod volume).restrict Ω
    ∃ T : weakH1Jets (F := F) (μ.prod volume) Ω →L[ℝ] Lp F 2 ρ,
      ∀ {u : (TangentPlane × ℝ) → F}, ContDiff ℝ 1 u →
        ∀ (hu : MemLp u 2 ν) (hD : MemLp (fderiv ℝ u) 2 ν),
        ∃ hj : (hu.toLp u, hD.toLp (fderiv ℝ u)) ∈ weakH1Jets (F := F) (μ.prod volume) Ω,
          T ⟨_, hj⟩ =ᵐ[ρ] fun x => u (x, g x) :=
  Lemma03LocalBoundedTrace.exists_bounded_trace_contDiffOn μ hO hK hKO hg hL hP hPb hPK
    hPinner hS hSP

/-- The end estimate in physical coordinates after flattening and reflection. -/
alias at_segment_end := Lemma03PhysicalEndTrace.physicalEnd_trace

/-- The cutoff trace on the original lateral wall of a round tube segment. -/
alias at_radial_segment_end := Lemma03RadialEndTrace.radialEnd_trace

/-- The trace estimate across the cut of a periodic tube. -/
alias at_periodic_cut := Lemma03TubeTrace.periodic_cutoff_trace_sq_le

/-- Lemma A.3 for graph charts, the lateral wall of a tube segment,
and the periodic cut. -/
theorem result :
    (type_of% @at_graph_chart.{u}) ∧
    (type_of% @at_segment_end.{u}) ∧
    (type_of% @at_radial_segment_end) ∧
    (type_of% @at_periodic_cut.{u}) :=
  ⟨@at_graph_chart.{u}, @at_segment_end.{u}, @at_radial_segment_end, @at_periodic_cut.{u}⟩

end DropFormation.Manuscript.AppA.Lemma03
