import DropFormation.Manuscript.AppA.Lemma03BoundedTrace
import DropFormation.Manuscript.AppA.Lemma03LocalChartGraph

/-!
The weak H¹ trace on a fixed compact part of a C¹ graph chart. The graph
needs to be C¹ only on an open neighborhood of the patch projection.
-/

open Filter MeasureTheory Set
open scoped ENNReal

namespace DropFormation.Manuscript.AppA.Lemma03LocalBoundedTrace

open Lemma03BoundedTrace Lemma03GraphChart Lemma03LocalChartGraph
open Lemma03PhysicalH1 Lemma03WeakGraphTrace

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X]
variable [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 1500000 in
/-- Bounded linear trace on the physical graph with its surface density. -/
theorem exists_bounded_trace_contDiffOn (μ : Measure X) [μ.IsAddHaarMeasure]
    {O K : Set X} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {g : X → ℝ} (hg : ContDiffOn ℝ 1 g O) {L : ℝ} (hL : 0 ≤ L)
    {P S : Set (X × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hPK : ∀ p ∈ P, p.1 ∈ K) (hPinner : ∀ p ∈ P, p.2 < g p.1 + L)
    (hS : IsCompact S) (hSP : S ⊆ P) :
    let Ω := graphPatch g P
    let W := {x : X | (x, g x) ∈ S}
    let ρ := (graphSurfaceMeasure μ (fderiv ℝ g)).restrict W
    let ν := (μ.prod volume).restrict Ω
    ∃ T : weakH1Jets (F := F) (μ.prod volume) Ω →L[ℝ] Lp F 2 ρ,
      ∀ {u : (X × ℝ) → F}, ContDiff ℝ 1 u →
        ∀ (hu : MemLp u 2 ν) (hD : MemLp (fderiv ℝ u) 2 ν),
        ∃ hj : (hu.toLp u, hD.toLp (fderiv ℝ u)) ∈ weakH1Jets (F := F) (μ.prod volume) Ω,
          T ⟨_, hj⟩ =ᵐ[ρ] fun x => u (x, g x) := by
  dsimp only
  obtain ⟨χ, V, M, _, hKV, _, _, _, _, _, hg', _, _, hM0, hM, hAgree, hDAgree⟩ :=
    exists_cutoff_graph_extension hK hO hKO hg
  let g' := χ * g
  let W := {x : X | (x, g x) ∈ S}
  let W' := {x : X | (x, g' x) ∈ S}
  have hValue (x : X) (hx : x ∈ V) : g' x = g x := hAgree hx
  have hGrad (x : X) (hx : x ∈ V) : fderiv ℝ g' x = fderiv ℝ g x := hDAgree hx
  have hPV {p : X × ℝ} (hp : p ∈ P) : p.1 ∈ V := hKV (hPK p hp)
  have hSV {p : X × ℝ} (hp : p ∈ S) : p.1 ∈ V := hPV (hSP hp)
  have hΩ : graphPatch g' P = graphPatch g P := by
    ext p
    change g' p.1 < p.2 ∧ p ∈ P ↔ g p.1 < p.2 ∧ p ∈ P
    constructor
    · exact fun ⟨hp, hPp⟩ => ⟨by simpa only [hValue p.1 (hPV hPp)] using hp, hPp⟩
    · exact fun ⟨hp, hPp⟩ => ⟨by simpa only [hValue p.1 (hPV hPp)] using hp, hPp⟩
  have hW : W' = W := by
    ext x
    change (x, g' x) ∈ S ↔ (x, g x) ∈ S
    constructor
    · intro hx
      simpa only [hValue x (hSV hx)] using hx
    · intro hx
      simpa only [hValue x (hSV hx)] using hx
  have hWm : MeasurableSet W := by
    rw [← hW]
    exact (hS.isClosed.preimage (continuous_id.prodMk hg'.continuous)).measurableSet
  have hρ : (graphSurfaceMeasure μ (fderiv ℝ g')).restrict W' =
      (graphSurfaceMeasure μ (fderiv ℝ g)).restrict W := by
    rw [hW]
    simp only [graphSurfaceMeasure, restrict_withDensity hWm]
    apply withDensity_congr_ae
    filter_upwards [ae_restrict_mem hWm] with x hx
    simp only [graphDensity, hGrad x (hSV hx)]
  have hP' : ∀ p ∈ P, p.2 < g' p.1 + L := fun p hp => by
    simpa only [hValue p.1 (hPV hp)] using hPinner p hp
  obtain ⟨T, hT⟩ := exists_bounded_trace (F := F) (μ := μ) (hg := hg') (L := L)
    (hM := hM) (hP := hP) (hPb := hPb) (hPinner := hP') hL hM0 hS hSP
  change ∃ T : weakH1Jets (F := F) (μ.prod volume) (graphPatch g P) →L[ℝ]
      Lp F 2 ((graphSurfaceMeasure μ (fderiv ℝ g)).restrict W), _
  rw [← hΩ, ← hρ]
  refine ⟨T, ?_⟩
  intro u hu hU hD
  obtain ⟨hj, hEval⟩ := hT hu hU hD
  refine ⟨hj, hEval.trans ?_⟩
  rw [hρ]
  apply (ae_restrict_iff' hWm).2
  exact ae_of_all _ fun x hx => congrArg (fun z => u (x, z)) (hValue x (hSV hx))

end DropFormation.Manuscript.AppA.Lemma03LocalBoundedTrace
