import DropFormation.Manuscript.AppA.Lemma03LocalEstimate
import DropFormation.Manuscript.AppA.Lemma03GraphJetAlgebra
import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppA.Lemma03WeakClosure

/-!
The physical trace on weak H¹ jets for a graph chart. A fixed cutoff equal
to one near the selected patch gives a bounded linear operator, whose
restriction to that patch agrees with classical boundary values.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03BoundedTrace

open Lemma03GraphChart Lemma03GraphJetAlgebra Lemma03GraphTransport
open Lemma03LocalMollify Lemma03PhysicalH1 Lemma03SurfaceTrace Lemma03TraceCompletion
open Lemma03WeakClosure Lemma03WeakCutoff Lemma03WeakGraphTrace

variable {X F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

private noncomputable abbrev valueCutoff (Ω : Set (X × ℝ)) (χ : (X × ℝ) → ℝ) (u : (X × ℝ) → F) :
    (X × ℝ) → F :=
  Ω.indicator (fun x => χ x • u x)

variable [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable abbrev derivativeCutoff (Ω : Set (X × ℝ)) (χ : (X × ℝ) → ℝ)
    (u : (X × ℝ) → F) (D : (X × ℝ) → (X × ℝ) →L[ℝ] F) :
    (X × ℝ) → (X × ℝ) →L[ℝ] F :=
  Ω.indicator (cutoffDerivative χ u D)

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem valueCutoff_add (Ω : Set (X × ℝ)) (χ : (X × ℝ) → ℝ) (u v : (X × ℝ) → F) :
    valueCutoff Ω χ (u + v) = valueCutoff Ω χ u + valueCutoff Ω χ v := by
  funext x
  by_cases h : x ∈ Ω <;> simp [valueCutoff, h, smul_add]

private theorem derivativeCutoff_add (Ω : Set (X × ℝ)) (χ : (X × ℝ) → ℝ) (u v : (X × ℝ) → F)
    (D E : (X × ℝ) → (X × ℝ) →L[ℝ] F) :
    derivativeCutoff Ω χ (u + v) (D + E) = derivativeCutoff Ω χ u D + derivativeCutoff Ω χ v E := by
  funext x
  by_cases h : x ∈ Ω
  · apply ContinuousLinearMap.ext
    intro e
    simp only [derivativeCutoff, indicator_of_mem h, Pi.add_apply, cutoffDerivative_apply,
      add_apply, smul_add]
    abel
  · simp [derivativeCutoff, h]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
private theorem valueCutoff_smul (Ω : Set (X × ℝ)) (χ : (X × ℝ) → ℝ) (u : (X × ℝ) → F)
    (c : ℝ) : valueCutoff Ω χ (c • u) = c • valueCutoff Ω χ u := by
  funext x
  by_cases h : x ∈ Ω <;> simp [valueCutoff, h, smul_comm (χ x) c]

private theorem derivativeCutoff_smul (Ω : Set (X × ℝ)) (χ : (X × ℝ) → ℝ) (u : (X × ℝ) → F)
    (D : (X × ℝ) → (X × ℝ) →L[ℝ] F) (c : ℝ) :
    derivativeCutoff Ω χ (c • u) (c • D) = c • derivativeCutoff Ω χ u D := by
  funext x
  by_cases h : x ∈ Ω
  · apply ContinuousLinearMap.ext
    intro e
    simp [derivativeCutoff, h, cutoffDerivative_apply, smul_add, smul_comm (χ x) c,
      smul_comm (fderiv ℝ χ x e) c]
  · simp [derivativeCutoff, h]

variable [MeasurableSpace X]

private theorem cutoff_congr {ν : Measure (X × ℝ)} {Ω : Set (X × ℝ)} (χ : (X × ℝ) → ℝ)
    {u v : (X × ℝ) → F} {D E : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hu : u =ᵐ[ν.restrict Ω] v) (hD : D =ᵐ[ν.restrict Ω] E) :
    (valueCutoff Ω χ u =ᵐ[ν] valueCutoff Ω χ v) ∧
      (derivativeCutoff Ω χ u D =ᵐ[ν] derivativeCutoff Ω χ v E) :=
  ⟨aeEq_indicator_of_restrict (hu.mono fun x hx => congrArg (fun w => χ x • w) hx),
    aeEq_indicator_of_restrict ((hu.and hD).mono fun x ⟨hx, hy⟩ => by
      simp [cutoffDerivative, hx, hy])⟩

variable [FiniteDimensional ℝ X] [BorelSpace X]
variable (μ : Measure X) [μ.IsAddHaarMeasure]
variable {g : X → ℝ} (hg : ContDiff ℝ 1 g) (L : ℝ) {M : ℝ}
variable (hM : ∀ x, ‖fderiv ℝ g x‖ ≤ M)
variable {P : Set (X × ℝ)} (hP : IsOpen P)
variable {χ : (X × ℝ) → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχc : HasCompactSupport χ)

private noncomputable abbrev sourceVolume (P : Set (X × ℝ)) (g : X → ℝ) : Measure (X × ℝ) :=
  (μ.prod volume).restrict (graphPatch g P)

private noncomputable abbrev collarPhysicalVolume (g : X → ℝ) (L : ℝ) : Measure (X × ℝ) :=
  (μ.prod volume).restrict (graphCollar g L)

include hg hP in
omit [FiniteDimensional ℝ X] in
private theorem patch_measurable : MeasurableSet (graphPatch g P) :=
  ((isOpen_lt (hg.continuous.comp continuous_fst) continuous_snd).inter hP).measurableSet

omit [FiniteDimensional ℝ X] [μ.IsAddHaarMeasure] in
include hg hP hχ hχc in
private theorem valueCutoff_mem {u : (X × ℝ) → F} (hu : MemLp u 2 (sourceVolume μ P g)) :
    MemLp (valueCutoff (graphPatch g P) χ u) 2 (collarPhysicalVolume μ g L) := by
  have hχtop := hχ.continuous.memLp_top_of_hasCompactSupport hχc (sourceVolume μ P g)
  have hΩ := patch_measurable hg hP
  have hv := (memLp_indicator_iff_restrict (μ := μ.prod volume) (p := 2)
    (f := fun x => χ x • u x) hΩ).2 (hu.smul hχtop)
  exact hv.mono_measure Measure.restrict_le_self

omit [μ.IsAddHaarMeasure] in
include hg hP hχ hχc in
private theorem derivativeCutoff_mem {u : (X × ℝ) → F} {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 (sourceVolume μ P g)) (hD : MemLp D 2 (sourceVolume μ P g)) :
    MemLp (derivativeCutoff (graphPatch g P) χ u D) 2 (collarPhysicalVolume μ g L) := by
  have hΩ := patch_measurable hg hP
  have hD' := (memLp_cutoff_pair (hχ.of_le (by simp)) hχc hu hD).2
  have hv := (memLp_indicator_iff_restrict (μ := μ.prod volume) (p := 2)
    (f := cutoffDerivative χ u D) hΩ).2 hD'
  exact hv.mono_measure Measure.restrict_le_self

private noncomputable def prepareJet {u : (X × ℝ) → F} {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 (sourceVolume μ P g)) (hD : MemLp D 2 (sourceVolume μ P g)) :
    VolumeJet (F := F) μ L :=
  graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM
    (valueCutoff_mem μ hg L hP hχ hχc hu) (derivativeCutoff_mem μ hg L hP hχ hχc hu hD)

private theorem prepareJet_congr {u v : (X × ℝ) → F} {D E : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 (sourceVolume μ P g)) (hD : MemLp D 2 (sourceVolume μ P g))
    (hv : MemLp v 2 (sourceVolume μ P g)) (hE : MemLp E 2 (sourceVolume μ P g))
    (hUv : u =ᵐ[sourceVolume μ P g] v) (hDE : D =ᵐ[sourceVolume μ P g] E) :
    prepareJet μ hg L hM hP hχ hχc hu hD = prepareJet μ hg L hM hP hχ hχc hv hE := by
  obtain ⟨h1, h2⟩ := cutoff_congr χ hUv hDE
  exact graphPullbackJet_congr hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM
    (valueCutoff_mem μ hg L hP hχ hχc hu) (valueCutoff_mem μ hg L hP hχ hχc hv)
    (derivativeCutoff_mem μ hg L hP hχ hχc hu hD) (derivativeCutoff_mem μ hg L hP hχ hχc hv hE)
    h1.restrict h2.restrict

set_option maxHeartbeats 4000000 in
private theorem prepareJet_add {u v : (X × ℝ) → F} {D E : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (hu : MemLp u 2 (sourceVolume μ P g)) (hD : MemLp D 2 (sourceVolume μ P g))
    (hv : MemLp v 2 (sourceVolume μ P g)) (hE : MemLp E 2 (sourceVolume μ P g))
    (hUV : MemLp (u + v) 2 (sourceVolume μ P g))
    (hDE : MemLp (D + E) 2 (sourceVolume μ P g)) :
    prepareJet μ hg L hM hP hχ hχc hUV hDE =
      prepareJet μ hg L hM hP hχ hχc hu hD + prepareJet μ hg L hM hP hχ hχc hv hE := by
  let U := valueCutoff (graphPatch g P) χ u
  let V := valueCutoff (graphPatch g P) χ v
  let A := derivativeCutoff (graphPatch g P) χ u D
  let B := derivativeCutoff (graphPatch g P) χ v E
  have hu' : MemLp U 2 (collarPhysicalVolume μ g L) := valueCutoff_mem μ hg L hP hχ hχc hu
  have hv' : MemLp V 2 (collarPhysicalVolume μ g L) := valueCutoff_mem μ hg L hP hχ hχc hv
  have hD' : MemLp A 2 (collarPhysicalVolume μ g L) := derivativeCutoff_mem μ hg L hP hχ hχc hu hD
  have hE' : MemLp B 2 (collarPhysicalVolume μ g L) := derivativeCutoff_mem μ hg L hP hχ hχc hv hE
  have hU' : MemLp (U + V) 2 (collarPhysicalVolume μ g L) := MemLp.add (f := U) (g := V) hu' hv'
  have hA' : MemLp (A + B) 2 (collarPhysicalVolume μ g L) := MemLp.add (f := A) (g := B) hD' hE'
  have heU : valueCutoff (graphPatch g P) χ (u + v) =ᵐ[collarPhysicalVolume μ g L] U + V :=
    Eventually.of_forall (congrFun (valueCutoff_add _ χ u v))
  have heA : derivativeCutoff (graphPatch g P) χ (u + v) (D + E) =ᵐ[collarPhysicalVolume μ g L] A + B :=
    Eventually.of_forall (congrFun (derivativeCutoff_add _ χ u v D E))
  have hAdd := graphPullbackJet_add hg.continuous.measurable μ L (hg.continuous_fderiv (by simp))
    (u := U) (v := V) (D := A) (E := B) hM hu' hv' hD' hE'
  have hEq := graphPullbackJet_congr hg.continuous.measurable μ L (hg.continuous_fderiv (by simp))
    (u := valueCutoff (graphPatch g P) χ (u + v)) (v := U + V)
    (D := derivativeCutoff (graphPatch g P) χ (u + v) (D + E)) (E := A + B) hM
    (valueCutoff_mem μ hg L hP hχ hχc hUV) hU'
    (derivativeCutoff_mem μ hg L hP hχ hχc hUV hDE) hA' heU heA
  exact hEq.trans hAdd

private theorem prepareJet_smul {u : (X × ℝ) → F} {D : (X × ℝ) → (X × ℝ) →L[ℝ] F}
    (c : ℝ) (hu : MemLp u 2 (sourceVolume μ P g)) (hD : MemLp D 2 (sourceVolume μ P g)) :
    prepareJet μ hg L hM hP hχ hχc (hu.const_smul c) (hD.const_smul c) =
      c • prepareJet μ hg L hM hP hχ hχc hu hD := by
  let hu' := valueCutoff_mem μ hg L hP hχ hχc hu
  let hD' := derivativeCutoff_mem μ hg L hP hχ hχc hu hD
  calc
    _ = graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM
          (hu'.const_smul c) (hD'.const_smul c) :=
      graphPullbackJet_congr hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM
        (valueCutoff_mem μ hg L hP hχ hχc (hu.const_smul c)) (hu'.const_smul c)
        (derivativeCutoff_mem μ hg L hP hχ hχc (hu.const_smul c) (hD.const_smul c)) (hD'.const_smul c)
        (Eventually.of_forall (congrFun (valueCutoff_smul _ χ u c)))
        (Eventually.of_forall (congrFun (derivativeCutoff_smul _ χ u D c)))
    _ = _ := graphPullbackJet_smul hg.continuous.measurable μ L
      (hg.continuous_fderiv (by simp)) hM c hu' hD'

private noncomputable def chartJetLinear :
    (Lp F 2 (sourceVolume μ P g) × Lp ((X × ℝ) →L[ℝ] F) 2 (sourceVolume μ P g)) →ₗ[ℝ]
      VolumeJet (F := F) μ L where
  toFun j := prepareJet μ hg L hM hP hχ hχc (Lp.memLp j.1) (Lp.memLp j.2)
  map_add' j k := by
    have hjk := MemLp.add (Lp.memLp j.1) (Lp.memLp k.1)
    have hDjk := MemLp.add (Lp.memLp j.2) (Lp.memLp k.2)
    exact (prepareJet_congr μ hg L hM hP hχ hχc (Lp.memLp (j.1 + k.1))
      (Lp.memLp (j.2 + k.2)) hjk hDjk (Lp.coeFn_add j.1 k.1) (Lp.coeFn_add j.2 k.2)).trans
      (prepareJet_add μ hg L hM hP hχ hχc (Lp.memLp j.1) (Lp.memLp j.2)
        (Lp.memLp k.1) (Lp.memLp k.2) hjk hDjk)
  map_smul' c j := by
    exact (prepareJet_congr μ hg L hM hP hχ hχc _ _ _ _ (Lp.coeFn_smul c j.1)
      (Lp.coeFn_smul c j.2)).trans (prepareJet_smul μ hg L hM hP hχ hχc c (Lp.memLp j.1)
        (Lp.memLp j.2))

variable [CompleteSpace F]
variable (hPb : Bornology.IsBounded P) (hPinner : ∀ x ∈ P, x.2 < g x.1 + L)
variable (hχP : tsupport χ ⊆ P)

private noncomputable def weakChartJetLinear :
    weakH1Jets (F := F) (μ.prod volume) (graphPatch g P) →ₗ[ℝ] collarCompletion (F := F) μ L :=
  ((chartJetLinear (F := F) μ hg L hM hP hχ hχc).comp
    (weakH1Jets (F := F) (μ.prod volume) (graphPatch g P)).subtype).codRestrict _ fun j => by
      obtain ⟨_, _, hmem⟩ := cutoff_mem_collarCompletion μ hg hM hP hPb hPinner hχ hχc hχP
        j.2 (Lp.memLp j.1.1) (Lp.memLp j.1.2)
      exact hmem

private theorem weakChartJetLinear_classical (hL : 0 ≤ L) (hM0 : 0 ≤ M)
    {u : (X × ℝ) → F} (huC : ContDiff ℝ 1 u)
    (hu : MemLp u 2 (sourceVolume μ P g)) (hD : MemLp (fderiv ℝ u) 2 (sourceVolume μ P g))
    (hj : (hu.toLp u, hD.toLp (fderiv ℝ u)) ∈ weakH1Jets (F := F) (μ.prod volume) (graphPatch g P)) :
    surfaceTrace μ (fderiv ℝ g) hM0 hM hL
        (weakChartJetLinear μ hg L hM hP hχ hχc hPb hPinner hχP ⟨_, hj⟩) =ᵐ[
          graphSurfaceMeasure μ (fderiv ℝ g)] fun x => χ (x, g x) • u (x, g x) := by
  let ν : Measure (X × ℝ) := μ.prod volume
  let Ω := graphPatch g P
  let σ := collarPhysicalVolume μ g L
  let w : (X × ℝ) → F := fun x => χ x • u x
  have hwC : ContDiff ℝ 1 w := (hχ.of_le (by simp)).smul huC
  have hwc : HasCompactSupport w := hχc.smul_right
  have hEnd (x : X) : w (x, g x + L) = 0 := by
    have hx : (x, g x + L) ∉ tsupport χ :=
      fun hx => (lt_irrefl (g x + L)) (hPinner _ (hχP hx))
    simp [w, image_eq_zero_of_notMem_tsupport hx]
  have hw : MemLp w 2 σ := hwC.continuous.memLp_of_hasCompactSupport hwc
  have hwD : MemLp (fderiv ℝ w) 2 σ :=
    (hwC.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (hwc.fderiv ℝ)
  have hDiff : fderiv ℝ w = cutoffDerivative χ u (fderiv ℝ u) := by
    funext x
    exact fderiv_smul_eq_cutoffDerivative (hχ.differentiable (by simp) x) (huC.differentiable_one x)
  have hOut (x : X × ℝ) (hx : x ∈ graphCollar g L) (hxΩ : x ∉ Ω) : x ∉ tsupport χ :=
    fun hy => hxΩ ⟨sub_pos.mp hx.1, hχP hy⟩
  have hValue : valueCutoff Ω χ u =ᵐ[σ] w := by
    apply (ae_restrict_iff' (measurableSet_graphCollar hg.continuous.measurable L)).2
    refine ae_of_all ν fun x hx => ?_
    by_cases h : x ∈ Ω
    · simp [valueCutoff, h, w]
    · simp [valueCutoff, h, w, image_eq_zero_of_notMem_tsupport (hOut x hx h)]
  have hGrad : derivativeCutoff Ω χ u (fderiv ℝ u) =ᵐ[σ] fderiv ℝ w := by
    apply (ae_restrict_iff' (measurableSet_graphCollar hg.continuous.measurable L)).2
    refine ae_of_all ν fun x hx => ?_
    rw [hDiff]
    by_cases h : x ∈ Ω
    · simp [derivativeCutoff, h]
    · simp [derivativeCutoff, h, cutoffDerivative_eq_zero_of_notMem_tsupport _ _ (hOut x hx h)]
  let k := weakChartJetLinear μ hg L hM hP hχ hχc hPb hPinner hχP ⟨(hu.toLp u, hD.toLp _), hj⟩
  have hk : k.1 = prepareJet μ hg L hM hP hχ hχc hu hD :=
    prepareJet_congr μ hg L hM hP hχ hχc (Lp.memLp (hu.toLp u)) (Lp.memLp (hD.toLp _)) hu hD
      (MemLp.coeFn_toLp hu) (MemLp.coeFn_toLp hD)
  have hMatch : prepareJet μ hg L hM hP hχ hχc hu hD =
      graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM hw hwD :=
    graphPullbackJet_congr hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM
      (valueCutoff_mem μ hg L hP hχ hχc hu) hw (derivativeCutoff_mem μ hg L hP hχ hχc hu hD) hwD
      hValue hGrad
  have hK : graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM hw hwD ∈
      collarCompletion (F := F) μ L := hk.trans hMatch ▸ k.2
  have hk' : k = ⟨_, hK⟩ := Subtype.ext (hk.trans hMatch)
  change surfaceTrace μ (fderiv ℝ g) hM0 hM hL k =ᵐ[_] _
  rw [hk']
  exact graphTrace_agrees μ hg hL hM0 hM hwC hwc hEnd hw hwD hK

include hg hM hP hPb hPinner in
set_option maxHeartbeats 1200000 in
/-- The bounded linear physical trace on a compact part of a C¹ chart.
For C¹ fields it agrees with evaluation on the actual wall of the patch. -/
theorem exists_bounded_trace (hL : 0 ≤ L) (hM0 : 0 ≤ M) {S : Set (X × ℝ)}
    (hS : IsCompact S) (hSP : S ⊆ P) :
    let Ω := graphPatch g P
    let W := {x : X | (x, g x) ∈ S}
    let ρ := (graphSurfaceMeasure μ (fderiv ℝ g)).restrict W
    ∃ T : weakH1Jets (F := F) (μ.prod volume) Ω →L[ℝ] Lp F 2 ρ,
      ∀ {u : (X × ℝ) → F}, ContDiff ℝ 1 u →
        ∀ (hu : MemLp u 2 (sourceVolume μ P g))
          (hD : MemLp (fderiv ℝ u) 2 (sourceVolume μ P g)),
        ∃ hj : (hu.toLp u, hD.toLp (fderiv ℝ u)) ∈ weakH1Jets (F := F) (μ.prod volume) Ω,
          T ⟨_, hj⟩ =ᵐ[ρ] fun x => u (x, g x) := by
  let Ω := graphPatch g P
  let W := {x : X | (x, g x) ∈ S}
  let ρ := graphSurfaceMeasure μ (fderiv ℝ g)
  let H := weakH1Jets (F := F) (μ.prod volume) Ω
  obtain ⟨ζ, hζ, hζc, hζP, hζS, C, hC, hBound⟩ :=
    Lemma03LocalEstimate.chartCutoff_bound (F := F) μ hg hL hM0 hM hP hPb hPinner hS hSP
  let A : H →ₗ[ℝ] Lp F 2 ρ := (surfaceTrace μ (fderiv ℝ g) hM0 hM hL).toLinearMap.comp
    (weakChartJetLinear μ hg L hM hP hζ hζc hPb hPinner hζP)
  have hA (j : H) : ‖A j‖ ≤ (2 * C) * ‖j‖ := by
    obtain ⟨hU, hD, hj, hbnd⟩ := hBound j.1.1 j.1.2 j.2 (Lp.memLp j.1.1) (Lp.memLp j.1.2)
    have he : A j = surfaceTrace μ (fderiv ℝ g) hM0 hM hL
        ⟨graphPullbackJet hg.continuous.measurable μ L (hg.continuous_fderiv (by simp)) hM hU hD,
          hj⟩ := rfl
    have h := (show ‖A j‖ ≤ C * (‖j.1.1‖ + ‖j.1.2‖) by
      rw [he]
      simpa only [Lp.norm_def] using hbnd)
    refine h.trans ?_
    have hx : ‖j.1.1‖ ≤ ‖j‖ := le_max_left _ _
    have hy : ‖j.1.2‖ ≤ ‖j‖ := le_max_right _ _
    calc
      _ ≤ C * (‖j‖ + ‖j‖) := mul_le_mul_of_nonneg_left (add_le_add hx hy) hC
      _ = _ := by ring
  let Aₗ := A.mkContinuous (2 * C) hA
  have hρ : ρ.restrict W ≤ (1 : ℝ≥0∞) • ρ := by
    simpa only [one_smul] using Measure.restrict_le_self (s := W) (μ := ρ)
  let r : Lp F 2 ρ →L[ℝ] Lp F 2 (ρ.restrict W) :=
    Lp.LpToLpOfMeasureLeSMul (by simp) hρ
  refine ⟨r.comp Aₗ, ?_⟩
  intro u huC hu hD
  have hw : WeakDerivative (μ.prod volume) Ω u (fderiv ℝ u) := weakDerivative_fderiv huC
  have hj : (hu.toLp u, hD.toLp (fderiv ℝ u)) ∈ H :=
    weakDerivative_congr hw (MemLp.coeFn_toLp hu).symm (MemLp.coeFn_toLp hD).symm
  refine ⟨hj, ?_⟩
  let j : H := ⟨(hu.toLp u, hD.toLp (fderiv ℝ u)), hj⟩
  have hTr : A j =ᵐ[ρ] fun x => ζ (x, g x) • u (x, g x) :=
    weakChartJetLinear_classical μ hg L hM hP hζ hζc hPb hPinner hζP hL hM0 huC hu hD hj
  have hW : MeasurableSet W :=
    (hS.isClosed.preimage (continuous_id.prodMk hg.continuous)).measurableSet
  have hOne : (fun x => ζ (x, g x) • u (x, g x)) =ᵐ[ρ.restrict W] fun x => u (x, g x) := by
    apply (ae_restrict_iff' hW).2
    refine ae_of_all ρ fun x hx => ?_
    have hz : ζ =ᶠ[𝓝 (x, g x)] (fun _ => 1) := hζS _ hx
    change ζ (x, g x) • u (x, g x) = u (x, g x)
    rw [hz.eq_of_nhds, one_smul]
  change r (A j) =ᵐ[ρ.restrict W] _
  exact (Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hρ (A j)).trans (hTr.restrict.trans hOne)

end DropFormation.Manuscript.AppA.Lemma03BoundedTrace
