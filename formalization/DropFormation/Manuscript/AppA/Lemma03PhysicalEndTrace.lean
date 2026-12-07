import DropFormation.Manuscript.AppA.Lemma03FlattenedEndTrace
import DropFormation.Manuscript.AppA.Lemma03WeakShear

/-!
A graph shear at the lateral wall of a tube segment preserves the axial
coordinate. The end reflection is applied after this shear. The resulting
trace is measured with the surface density of the physical graph.
-/

open Function MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03PhysicalEndTrace

open Lemma03FlattenedEndTrace Lemma03GraphChart Lemma03GraphTransport Lemma03LocalMollify
open Lemma03SurfaceTrace Lemma03TraceCompletion Lemma03WeakCutoff Lemma03WeakGraphTrace
open Lemma03WeakShear

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
variable [MeasurableSpace X] [BorelSpace X]

/-- The physical liquid near the axial end of a lateral graph chart. -/
def physicalEndPatch {g : X × ℝ → ℝ} (hg : Measurable g) (P : Set ((X × ℝ) × ℝ)) :
    Set ((X × ℝ) × ℝ) := graphPatch g (graphShear hg '' P) ∩ {p | 0 < p.1.2}

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
/-- The flattened wall at inward coordinate zero parametrizes the physical graph. -/
theorem graphShear_flatWall {g : X × ℝ → ℝ} (hg : Measurable g) (x : X × ℝ) :
    graphShear hg (x, 0) = (x, g x) := by
  change (x, g x + 0) = (x, g x)
  rw [add_zero]

omit [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [BorelSpace X] in
/-- Flattening changes the normal coordinate and leaves the axial cut unchanged. -/
theorem preimage_physicalEndPatch {g : X × ℝ → ℝ} (hg : Measurable g) (P : Set ((X × ℝ) × ℝ)) :
    graphShear hg ⁻¹' physicalEndPatch hg P = positiveAxialPatch P := by
  ext p
  have hImg : graphShear hg p ∈ graphShear hg '' P ↔ p ∈ P := by
    constructor
    · rintro ⟨q, hq, heq⟩
      exact (graphShear hg).injective heq ▸ hq
    · intro hp
      exact ⟨p, hp, rfl⟩
  change ((g p.1 < g p.1 + p.2 ∧ graphShear hg p ∈ graphShear hg '' P) ∧ 0 < p.1.2) ↔
    ((0 < p.2 ∧ p ∈ P) ∧ 0 < p.1.2)
  have hNormal : g p.1 < g p.1 + p.2 ↔ 0 < p.2 := by
    constructor <;> intro h <;> linarith
  rw [hImg, hNormal]

omit [NormedSpace ℝ X] [FiniteDimensional ℝ X] in
theorem isOpen_physicalEndPatch {g : X × ℝ → ℝ} (hg : Continuous g) {P : Set ((X × ℝ) × ℝ)}
    (hP : IsOpen P) : IsOpen (physicalEndPatch hg.measurable P) := by
  have hImg : IsOpen (graphShear hg.measurable '' P) :=
    (graphShearHomeomorph hg.measurable hg).isOpen_image.2 hP
  exact ((isOpen_lt (hg.comp continuous_fst) continuous_snd).inter hImg).inter
    (isOpen_lt continuous_const continuous_fst.snd)

theorem isBounded_physicalEndPatch {g : X × ℝ → ℝ} (hg : Continuous g) {P : Set ((X × ℝ) × ℝ)}
    (hP : Bornology.IsBounded P) : Bornology.IsBounded (physicalEndPatch hg.measurable P) := by
  have hS : Continuous (graphShear hg.measurable) := (graphShearHomeomorph hg.measurable hg).continuous
  exact (hP.isCompact_closure.image hS).isBounded.subset
    ((show physicalEndPatch hg.measurable P ⊆ graphShear hg.measurable '' P from
      inter_subset_left.trans inter_subset_right).trans (image_mono subset_closure))

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [FiniteDimensional ℝ X] [BorelSpace X] in
private theorem flatGraphSurfaceMeasure (m : Measure (X × ℝ)) :
    graphSurfaceMeasure m (fderiv ℝ (fun _ : X × ℝ => (0 : ℝ))) = m := by
  have hρ : (fun x : X × ℝ => ENNReal.ofReal
      (graphDensity (fderiv ℝ (fun _ : X × ℝ => (0 : ℝ))) x)) = 1 := by
    funext x
    simp [graphDensity]
  unfold graphSurfaceMeasure
  rw [hρ, withDensity_one]

omit [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] in
private theorem flatWallSlope (p : X × ℝ) : ‖fderiv ℝ (fun _ : X × ℝ => (0 : ℝ)) p‖ ≤ 0 := by
  simp

private theorem norm_flatSurfaceTrace (μ : Measure X) [μ.IsAddHaarMeasure] {L : ℝ} (hL : 0 ≤ L)
    (j : collarCompletion (F := F) (μ.prod volume) L) :
    ‖surfaceTrace (μ.prod volume) (fderiv ℝ (fun _ : X × ℝ => (0 : ℝ))) le_rfl flatWallSlope hL j‖ =
      ‖traceOnCompletion (μ.prod volume) L hL j‖ := by
  let m : Measure (X × ℝ) := μ.prod volume
  let A := fderiv ℝ (fun _ : X × ℝ => (0 : ℝ))
  let v := traceOnCompletion m L hL j
  have he : (surfaceTrace m A le_rfl flatWallSlope hL j : (X × ℝ) → F) =ᵐ[graphSurfaceMeasure m A] v :=
    surfaceInclusion_ae m A le_rfl flatWallSlope v
  have hn := eLpNorm_congr_ae (p := (2 : ℝ≥0∞)) he
  rw [Lp.norm_def, Lp.norm_def]
  change (eLpNorm (surfaceTrace m A le_rfl flatWallSlope hL j) 2 (graphSurfaceMeasure m A)).toReal =
    (eLpNorm v 2 m).toReal
  rw [hn, flatGraphSurfaceMeasure m]

/-- The Euclidean length of the two partial derivatives of the graph. -/
noncomputable def wallGradientSize (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt ((fderiv ℝ g p (1, 0)) ^ 2 + (fderiv ℝ g p (0, 1)) ^ 2)

theorem graphDensity_wallGradientSize (g : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    graphDensity (wallGradientSize g) p =
      Real.sqrt (1 + ((fderiv ℝ g p (1, 0)) ^ 2 + (fderiv ℝ g p (0, 1)) ^ 2)) := by
  unfold graphDensity wallGradientSize
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]

private theorem norm_wallGradientSize_le {g : ℝ × ℝ → ℝ} {M : ℝ}
    (hM0 : 0 ≤ M) (hM : ∀ p, ‖fderiv ℝ g p‖ ≤ M) (p : ℝ × ℝ) :
    ‖wallGradientSize g p‖ ≤ Real.sqrt 2 * M := by
  have hunit (v : ℝ × ℝ) (hv : ‖v‖ = 1) : ‖fderiv ℝ g p v‖ ≤ M :=
    ((fderiv ℝ g p).le_opNorm v).trans (by simpa only [hv, mul_one] using hM p)
  have h₁ := (sq_le_sq₀ (norm_nonneg _) hM0).2 (hunit (1, 0) (by simp [Prod.norm_def]))
  have h₂ := (sq_le_sq₀ (norm_nonneg _) hM0).2 (hunit (0, 1) (by simp [Prod.norm_def]))
  have hs₁ : (fderiv ℝ g p (1, 0)) ^ 2 ≤ M ^ 2 := by simpa [Real.norm_eq_abs] using h₁
  have hs₂ : (fderiv ℝ g p (0, 1)) ^ 2 ≤ M ^ 2 := by simpa [Real.norm_eq_abs] using h₂
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hM0)).1
  unfold wallGradientSize
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity), mul_pow,
    Real.sq_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  linarith only [hs₁, hs₂]

set_option maxHeartbeats 1600000 in
/-- The trace at an axial end of a physical C¹ lateral graph follows by
flattening the wall before reflecting. The estimate uses the original
physical volume norms and the graph surface measure. -/
theorem physicalEnd_trace (μ : Measure ℝ) [μ.IsAddHaarMeasure]
    {g : ℝ × ℝ → ℝ} (hg : ContDiff ℝ 1 g) {M L : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, ‖fderiv ℝ g p‖ ≤ M) (hL : 0 ≤ L)
    {P S : Set ((ℝ × ℝ) × ℝ)} (hP : IsOpen P) (hPb : Bornology.IsBounded P)
    (hSym : ∀ p, axialReflection p ∈ P ↔ p ∈ P) (hInner : ∀ p ∈ P, p.2 < L)
    (hS : IsCompact S) (hSP : S ⊆ P) :
    let Φ := graphShear hg.continuous.measurable
    let Ωp := physicalEndPatch hg.continuous.measurable P
    let Ωf := positiveAxialPatch P
    let Ω := graphPatch (fun _ => 0) P
    let ν := ((μ.prod volume).prod volume : Measure ((ℝ × ℝ) × ℝ))
    let σ := ν.restrict (graphCollar (fun _ => 0) L)
    ∃ χ : ((ℝ × ℝ) × ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧ tsupport χ ⊆ P ∧
      (∀ p ∈ S, χ =ᶠ[𝓝 p] fun _ => 1) ∧
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (u : ((ℝ × ℝ) × ℝ) → F) (D : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) →L[ℝ] F),
          WeakDerivative ν Ωp u D → MemLp u 2 (ν.restrict Ωp) → MemLp D 2 (ν.restrict Ωp) →
          ∃ v : ((ℝ × ℝ) × ℝ) → F, ∃ E : ((ℝ × ℝ) × ℝ) → ((ℝ × ℝ) × ℝ) →L[ℝ] F,
            EqOn v (u ∘ Φ) Ωf ∧ EqOn E (pullbackDerivative hg.continuous.measurable (fderiv ℝ g) D) Ωf ∧
            let U := Ω.indicator (fun x => χ x • v x)
            let J := Ω.indicator (cutoffDerivative χ v E)
            ∃ hU : MemLp U 2 σ, ∃ hJ : MemLp J 2 σ,
              ∃ hj : graphPullbackJet (measurable_const : Measurable (fun _ : ℝ × ℝ => (0 : ℝ)))
                  (μ.prod volume) L ((contDiff_const : ContDiff ℝ 1 (fun _ : ℝ × ℝ => (0 : ℝ))).continuous_fderiv (by simp))
                  flatWallSlope hU hJ ∈ collarCompletion (F := F) (μ.prod volume) L,
                ‖surfaceTrace (μ.prod volume) (wallGradientSize g)
                    (mul_nonneg (Real.sqrt_nonneg 2) hM0) (norm_wallGradientSize_le hM0 hM) hL ⟨_, hj⟩‖ ≤
                  C * ((eLpNorm u 2 (ν.restrict Ωp)).toReal + (eLpNorm D 2 (ν.restrict Ωp)).toReal) := by
  obtain ⟨χ, hχ, hχc, hχP, hχS, C, hC, hTrace⟩ :=
    flattenedEnd_trace (V := F) μ hL hP hPb hSym hInner hS hSP
  let m : Measure (ℝ × ℝ) := μ.prod volume
  let ν : Measure ((ℝ × ℝ) × ℝ) := m.prod volume
  let Φ := graphShear hg.continuous.measurable
  let Ωp := physicalEndPatch hg.continuous.measurable P
  let Ωf := positiveAxialPatch P
  let Mgeo := Real.sqrt 2 * M
  have hMgeo : 0 ≤ Mgeo := mul_nonneg (Real.sqrt_nonneg 2) hM0
  have hGrad : ∀ p, ‖wallGradientSize g p‖ ≤ Mgeo := norm_wallGradientSize_le hM0 hM
  let Q := Real.sqrt (Real.sqrt (1 + Mgeo ^ 2))
  have hΩp : IsOpen Ωp := isOpen_physicalEndPatch hg.continuous hP
  have hΩpb : Bornology.IsBounded Ωp := isBounded_physicalEndPatch hg.continuous hPb
  have hPre : Φ ⁻¹' Ωp = Ωf := preimage_physicalEndPatch hg.continuous.measurable P
  have hMP : MeasurePreserving Φ (ν.restrict Ωf) (ν.restrict Ωp) := by
    rw [← hPre]
    exact (graphShear_measurePreserving m hg.continuous.measurable).restrict_preimage hΩp.measurableSet
  refine ⟨χ, hχ, hχc, hχP, hχS, Q * (C * (1 + M)), by positivity, ?_⟩
  intro u D hw hu hD
  let uF := u ∘ Φ
  let DF := pullbackDerivative hg.continuous.measurable (fderiv ℝ g) D
  have hWeakFlat : WeakDerivative ν Ωf uF DF := by
    rw [← hPre]
    exact weakDerivative_graphShear m hg hΩp hw hu hD
  have hMemFlat : MemLp uF 2 (ν.restrict Ωf) ∧ MemLp DF 2 (ν.restrict Ωf) := by
    rw [← hPre]
    exact memLp_graphShear m hg hΩp.measurableSet hΩpb hu hD
  obtain ⟨v, E, hvEq, hEEq, hU, hJ, hj, hT⟩ := hTrace uF DF hWeakFlat hMemFlat.1 hMemFlat.2
  have huNorm : eLpNorm uF 2 (ν.restrict Ωf) = eLpNorm u 2 (ν.restrict Ωp) :=
    eLpNorm_comp_measurePreserving hu.1 hMP
  have hDNorm : eLpNorm DF 2 (ν.restrict Ωf) ≤
      ENNReal.ofReal (1 + M) * eLpNorm D 2 (ν.restrict Ωp) := by
    rw [← eLpNorm_comp_measurePreserving hD.1 hMP]
    exact eLpNorm_le_mul_eLpNorm_of_ae_le_mul
      (ae_of_all _ (norm_pullbackDerivative_le hg.continuous.measurable D hM)) 2
  have hDReal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD.eLpNorm_ne_top) hDNorm
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 1 + M)] at hDReal
  let j : collarCompletion (F := F) m L := ⟨_, hj⟩
  let t := traceOnCompletion m L hL j
  have ht : ‖t‖ ≤ C * ((eLpNorm u 2 (ν.restrict Ωp)).toReal +
      (1 + M) * (eLpNorm D 2 (ν.restrict Ωp)).toReal) := by
    rw [← norm_flatSurfaceTrace μ hL j, ← huNorm]
    exact hT.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hDReal) hC)
  have hSurfaceBound : ‖surfaceTrace m (wallGradientSize g) hMgeo hGrad hL j‖ ≤ Q * ‖t‖ :=
    ((surfaceInclusion m (wallGradientSize g) hMgeo hGrad).le_opNorm t).trans
      (mul_le_mul_of_nonneg_right (surfaceInclusion_opNorm_le m (wallGradientSize g) hMgeo hGrad) (norm_nonneg t))
  refine ⟨v, E, hvEq, hEEq, hU, hJ, hj, hSurfaceBound.trans ?_⟩
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Q)).trans ?_
  have hU0 : 0 ≤ (eLpNorm u 2 (ν.restrict Ωp)).toReal := ENNReal.toReal_nonneg
  have hUs : (eLpNorm u 2 (ν.restrict Ωp)).toReal ≤
      (1 + M) * (eLpNorm u 2 (ν.restrict Ωp)).toReal := by
    nlinarith [mul_nonneg hM0 hU0]
  have hsum : (eLpNorm u 2 (ν.restrict Ωp)).toReal +
      (1 + M) * (eLpNorm D 2 (ν.restrict Ωp)).toReal ≤
      (1 + M) * ((eLpNorm u 2 (ν.restrict Ωp)).toReal +
        (eLpNorm D 2 (ν.restrict Ωp)).toReal) := by
    rw [mul_add]
    exact add_le_add hUs le_rfl
  calc
    _ ≤ Q * (C * ((1 + M) * ((eLpNorm u 2 (ν.restrict Ωp)).toReal +
        (eLpNorm D 2 (ν.restrict Ωp)).toReal))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum hC) (by positivity)
    _ = _ := by ring

end DropFormation.Manuscript.AppA.Lemma03PhysicalEndTrace
