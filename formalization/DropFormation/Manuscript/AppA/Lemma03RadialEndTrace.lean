import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma03PhysicalEndTrace
import DropFormation.Manuscript.AppA.Lemma03RadialChart

/-!
The local trace at either end of a round tube segment. The affine chart
preserves Cartesian volume. The graph shear then flattens the wall before
reflection across the axial end.
-/

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace DropFormation.Manuscript.AppA.Lemma03RadialEndTrace

open Lemma03AffineTransport Lemma03EndExtension Lemma03FlattenedEndTrace
open Lemma03GraphChart Lemma03GraphTransport Lemma03LocalMollify Lemma03PhysicalEndTrace
open Lemma03RadialChart Lemma03SurfaceTrace Lemma03TraceCompletion Lemma03WeakCutoff
open Lemma03WeakGraphTrace

private abbrev WallBase := ℝ × ℝ
private abbrev WallCoordinates := WallBase × ℝ
private abbrev flatGraph : WallBase → ℝ := fun _ => 0

private theorem isOpen_tubeSegment {h : ℝ → ℝ} (hh : Continuous h) (lo hi : ℝ) :
    IsOpen (tubeSegment h lo hi) := by
  have hcoord (i : Fin 3) : Continuous fun x : Cartesian => x i := (EuclideanSpace.proj i).continuous
  change IsOpen ((fun x : Cartesian => x 2) ⁻¹' Ioo lo hi ∩
    {x : Cartesian | x 0 ^ 2 + x 1 ^ 2 < h (x 2) ^ 2})
  exact (isOpen_Ioo.preimage (hcoord 2)).inter
    (isOpen_lt (((hcoord 0).pow 2).add ((hcoord 1).pow 2)) ((hh.comp (hcoord 2)).pow 2))

private theorem norm_wallGradientSize_bound {g : WallBase → ℝ} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p, ‖fderiv ℝ g p‖ ≤ M) (p : WallBase) : ‖wallGradientSize g p‖ ≤ Real.sqrt 2 * M := by
  have hcomponent (e : WallBase) (he : ‖e‖ = 1) : (fderiv ℝ g p e) ^ 2 ≤ M ^ 2 := by
    have hop := ((fderiv ℝ g p).le_opNorm e).trans (by simpa only [he, mul_one] using hM p)
    simpa [Real.norm_eq_abs] using (sq_le_sq₀ (norm_nonneg _) hM0).2 hop
  have h₁ := hcomponent (1, 0) (by simp [Prod.norm_def])
  have h₂ := hcomponent (0, 1) (by simp [Prod.norm_def])
  unfold wallGradientSize
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ Real.sqrt (2 * M ^ 2) := Real.sqrt_le_sqrt (by linarith only [h₁, h₂])
    _ = _ := by rw [Real.sqrt_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.sqrt_sq hM0]

private theorem flatGraphSlope (p : WallBase) : ‖fderiv ℝ flatGraph p‖ ≤ 0 := by
  simp

private theorem flatGraphDeriv_continuous : Continuous (fderiv ℝ flatGraph) :=
  (contDiff_const : ContDiff ℝ 1 flatGraph).continuous_fderiv (by simp)

private theorem axialSeam_surface_null (g : WallBase → ℝ) :
    graphSurfaceMeasure ((volume : Measure ℝ).prod volume) (wallGradientSize g)
      {x : WallBase | x.2 = 0} = 0 := by
  have hSet : {x : WallBase | x.2 = 0} = (univ : Set ℝ) ×ˢ ({0} : Set ℝ) := by
    ext x
    simp
  apply withDensity_absolutelyContinuous
  rw [hSet, Measure.prod_prod]
  simp

private theorem physicalEndPatch_eq_image_inter {Ω : Set Cartesian} {W P : Set WallCoordinates}
    {g : WallBase → ℝ} (hg : Measurable g) (A : Cartesian ≃ₜ WallCoordinates)
    (hGeo : A '' Ω ∩ W = graphPatch g W ∩ {q | 0 < q.1.2})
    (hP : graphShear hg '' P ⊆ W) :
    physicalEndPatch hg P = A '' Ω ∩ graphShear hg '' P := by
  ext q
  change ((g q.1 < q.2 ∧ q ∈ graphShear hg '' P) ∧ 0 < q.1.2) ↔
    q ∈ A '' Ω ∧ q ∈ graphShear hg '' P
  constructor
  · rintro ⟨⟨hqG, hqP⟩, hqz⟩
    have hq : q ∈ A '' Ω ∩ W := by
      rw [hGeo]
      exact ⟨⟨hqG, hP hqP⟩, hqz⟩
    exact ⟨hq.1, hqP⟩
  · rintro ⟨hqA, hqP⟩
    have hq : q ∈ graphPatch g W ∩ {q | 0 < q.1.2} := by
      rw [← hGeo]
      exact ⟨hqA, hP hqP⟩
    exact ⟨⟨hq.1.1, hqP⟩, hq.2⟩

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

set_option maxHeartbeats 1200000 in
/-- In a fixed neighborhood of either lateral end, the round tube has a
bounded trace in its graph surface measure. The affine chart gives exact
value-norm transport and costs its inverse operator norm on derivatives. -/
theorem radialEnd_trace {h : ℝ → ℝ} (hh : ContDiff ℝ 1 h) {lo hi : ℝ} (hseg : lo < hi)
    (a : Bool) {x₀ : Cartesian} (hz : x₀ 2 = segmentEnd a lo hi) (hpos : 0 < h (x₀ 2))
    (hwall : x₀ 0 ^ 2 + x₀ 1 ^ 2 = h (x₀ 2) ^ 2) :
    ∃ (i : Fin 2) (n : Bool) (g : WallBase → ℝ) (M : ℝ) (P : Set WallCoordinates),
      ∃ (hg : ContDiff ℝ 1 g) (hM0 : 0 ≤ M)
        (hGrad : ∀ x, ‖wallGradientSize g x‖ ≤ Real.sqrt 2 * M),
      let z₀ := segmentEnd a lo hi
      let A := radialChart i n a z₀
      let B := (radialSplit i n a).symm
      let b : WallCoordinates := ((0, coordinateSign a (-z₀)), 0)
      let c := -(B b)
      let Ψ := affineChart B c
      let Φ := graphShear hg.continuous.measurable
      let p₀ : WallCoordinates := ((A x₀).1, 0)
      let Ω := tubeSegment h lo hi
      let V := Ω ∩ A ⁻¹' (Φ '' P)
      let Ωp := physicalEndPatch hg.continuous.measurable P
      let Ωf := positiveAxialPatch P
      let m : Measure WallBase := (volume : Measure ℝ).prod volume
      let ν : Measure WallCoordinates := m.prod volume
      let σ := ν.restrict (graphCollar flatGraph 1)
      let ρ := graphSurfaceMeasure m (wallGradientSize g)
      IsOpen P ∧ Bornology.IsBounded P ∧ p₀ ∈ P ∧ (A x₀).1.2 = 0 ∧ Φ p₀ = A x₀ ∧
      (∀ p ∈ P, p.2 < 1) ∧ (∀ p, axialReflection p ∈ P ↔ p ∈ P) ∧ Ψ = A.symm ∧
      MeasurePreserving Ψ ν (volume : Measure Cartesian) ∧ Ψ ⁻¹' V = Ωp ∧
      ρ {x : WallBase | x.2 = 0} = 0 ∧
      ∀ S : Set WallCoordinates, IsCompact S → S ⊆ P →
        let W := {x : WallBase | (x, 0) ∈ S ∧ 0 < x.2}
        ∃ χ : WallCoordinates → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ HasCompactSupport χ ∧
          tsupport χ ⊆ P ∧ (∀ p ∈ S, χ =ᶠ[𝓝 p] fun _ => 1) ∧
          ∃ C : ℝ, 0 ≤ C ∧
            ∀ (u : Cartesian → F) (D : Cartesian → Cartesian →L[ℝ] F),
              WeakDerivative volume Ω u D → MemLp u 2 (volume.restrict Ω) →
              MemLp D 2 (volume.restrict Ω) →
              ∃ v : WallCoordinates → F, ∃ E : WallCoordinates → WallCoordinates →L[ℝ] F,
                EqOn v ((u ∘ Ψ) ∘ Φ) Ωf ∧
                EqOn E (pullbackDerivative hg.continuous.measurable (fderiv ℝ g)
                  (affinePullbackDerivative B c D)) Ωf ∧
                let U := (graphPatch flatGraph P).indicator (fun p => χ p • v p)
                let J := (graphPatch flatGraph P).indicator (cutoffDerivative χ v E)
                ∃ hU : MemLp U 2 σ, ∃ hJ : MemLp J 2 σ,
                  ∃ hj : graphPullbackJet (measurable_const : Measurable flatGraph) m 1
                    flatGraphDeriv_continuous flatGraphSlope hU hJ ∈ collarCompletion (F := F) m 1,
                  ∃ t : Lp F 2 (ρ.restrict W),
                  t =ᵐ[ρ.restrict W] surfaceTrace m (wallGradientSize g)
                    (mul_nonneg (Real.sqrt_nonneg 2) hM0) hGrad (by norm_num : 0 ≤ (1 : ℝ)) ⟨_, hj⟩ ∧
                  ‖t‖ ≤ C *
                    ((eLpNorm u 2 (volume.restrict Ω)).toReal + ‖B.toContinuousLinearMap‖ *
                      (eLpNorm D 2 (volume.restrict Ω)).toReal) := by
  obtain ⟨i, n, g, M, W, hW, _, hxW, hxz, hxG, hg, hM0, hM, _, hGeo⟩ :=
    exists_radialEndGraph hh hseg a hz hpos hwall
  let z₀ := segmentEnd a lo hi
  let A := radialChart i n a z₀
  let B := (radialSplit i n a).symm
  let b : WallCoordinates := ((0, coordinateSign a (-z₀)), 0)
  let c := -(B b)
  let Ψ := affineChart B c
  let Φ := graphShear hg.continuous.measurable
  let p₀ : WallCoordinates := ((A x₀).1, 0)
  let Ω := tubeSegment h lo hi
  let m : Measure WallBase := (volume : Measure ℝ).prod volume
  let ν : Measure WallCoordinates := m.prod volume
  have hΨ : Ψ = A.symm := by
    apply Homeomorph.ext
    intro p
    change B p + -(B b) = (affineChart (radialSplit i n a) b).symm p
    rw [affineChart_symm_apply]
    change B p + -(B b) = B (p - b)
    rw [map_sub, sub_eq_add_neg]
  have hMP : MeasurePreserving Ψ ν (volume : Measure Cartesian) := by
    rw [hΨ]
    exact (measurePreserving_radialChart i n a z₀).symm A.toMeasurableEquiv
  have hΦ : Φ p₀ = A x₀ := by
    rw [show Φ p₀ = ((A x₀).1, g (A x₀).1) from graphShear_flatWall hg.continuous.measurable _]
    exact Prod.ext rfl hxG.symm
  have hΦC : Continuous Φ := (graphShearHomeomorph hg.continuous.measurable hg.continuous).continuous
  let Q : Set WallCoordinates := Φ ⁻¹' W ∩ {p | p.2 < 1} ∩ Metric.ball p₀ 1
  have hQ : IsOpen Q := ((hW.preimage hΦC).inter (isOpen_lt continuous_snd continuous_const)).inter
    Metric.isOpen_ball
  have hQb : Bornology.IsBounded Q := Metric.isBounded_ball.subset inter_subset_right
  have hp₀W : Φ p₀ ∈ W := by
    rw [hΦ]
    exact hxW
  have hp₀ : p₀ ∈ Q :=
    ⟨⟨hp₀W, show p₀.2 < (1 : ℝ) from zero_lt_one⟩, Metric.mem_ball_self zero_lt_one⟩
  have hpz : p₀.1.2 = 0 := hxz
  obtain ⟨P, hP, hPb, hpP, hPQ, hSym⟩ := exists_symmetric_end_patch hpz hQ hQb hp₀
  have hInner (p : WallCoordinates) (hp : p ∈ P) : p.2 < 1 := (hPQ hp).1.2
  have hΦW : Φ '' P ⊆ W := by
    rintro q ⟨p, hp, rfl⟩
    exact (hPQ hp).1.1
  let V := Ω ∩ A ⁻¹' (Φ '' P)
  let Ωp := physicalEndPatch hg.continuous.measurable P
  have hImage : Ωp = A '' Ω ∩ Φ '' P :=
    physicalEndPatch_eq_image_inter hg.continuous.measurable A hGeo hΦW
  have hV : IsOpen V := (isOpen_tubeSegment hh.continuous lo hi).inter
    (((graphShearHomeomorph hg.continuous.measurable hg.continuous).isOpen_image.2 hP).preimage A.continuous)
  have hPre : Ψ ⁻¹' V = Ωp := by
    rw [hΨ, hImage]
    ext q
    change (A.symm q ∈ Ω ∧ A (A.symm q) ∈ Φ '' P) ↔ (q ∈ A '' Ω ∧ q ∈ Φ '' P)
    rw [A.apply_symm_apply]
    constructor
    · rintro ⟨hq, hqP⟩
      exact ⟨⟨A.symm q, hq, A.apply_symm_apply q⟩, hqP⟩
    · rintro ⟨⟨x, hx, rfl⟩, hqP⟩
      exact ⟨by simpa only [A.symm_apply_apply] using hx, hqP⟩
  have hGrad := norm_wallGradientSize_bound hM0 hM
  refine ⟨i, n, g, M, P, hg, hM0, hGrad, hP, hPb, hpP, hxz, hΦ, hInner, hSym, hΨ, hMP, hPre,
    axialSeam_surface_null g, ?_⟩
  intro S hS hSP
  let W := {x : WallBase | (x, 0) ∈ S ∧ 0 < x.2}
  let ρ := graphSurfaceMeasure m (wallGradientSize g)
  have hρ : ρ.restrict W ≤ (1 : ℝ≥0∞) • ρ := by
    simpa only [one_smul] using Measure.restrict_le_self (s := W) (μ := ρ)
  let R : Lp F 2 ρ →L[ℝ] Lp F 2 (ρ.restrict W) := Lp.LpToLpOfMeasureLeSMul (by simp) hρ
  have hR : ‖R‖ ≤ 1 := by
    simpa only [R, ENNReal.toReal_one, Real.one_rpow] using
      (Lp.norm_LpToLpOfMeasureLeSMul_le (E := F) (p := 2) (by simp) hρ)
  obtain ⟨χ, hχ, hχc, hχP, hχS, C, hC, hT⟩ := physicalEnd_trace (F := F) (volume : Measure ℝ)
    hg hM0 hM (by norm_num : 0 ≤ (1 : ℝ)) hP hPb hSym hInner hS hSP
  refine ⟨χ, hχ, hχc, hχP, hχS, C, hC, ?_⟩
  intro u D hw hu hD
  let uP := u ∘ Ψ
  let DP := affinePullbackDerivative B c D
  have hμV : (volume : Measure Cartesian).restrict V ≤ volume.restrict Ω :=
    Measure.restrict_mono_set _ inter_subset_left
  have huV := hu.mono_measure hμV
  have hDV := hD.mono_measure hμV
  have hWP : WeakDerivative ν Ωp uP DP := by
    rw [← hPre]
    exact weakDerivative_affinePullback B c hMP hV.measurableSet (weakDerivative_restrict inter_subset_left hw)
  have huP : MemLp uP 2 (ν.restrict Ωp) := by
    rw [← hPre]
    exact memLp_affinePullback B c hMP hV.measurableSet huV
  have hDP : MemLp DP 2 (ν.restrict Ωp) := by
    rw [← hPre]
    exact memLp_affinePullbackDerivative B c hMP hV.measurableSet hDV
  obtain ⟨v, E, hv, hE, hU, hJ, hj, ht⟩ := hT uP DP hWP huP hDP
  have hNuV : eLpNorm uP 2 (ν.restrict Ωp) = eLpNorm u 2 (volume.restrict V) := by
    rw [← hPre]
    exact eLpNorm_affinePullback B c hMP hV.measurableSet huV.aestronglyMeasurable
  have hNu : (eLpNorm uP 2 (ν.restrict Ωp)).toReal ≤ (eLpNorm u 2 (volume.restrict Ω)).toReal :=
    ENNReal.toReal_mono hu.eLpNorm_ne_top (hNuV.le.trans (eLpNorm_mono_measure u hμV))
  have hNDV : eLpNorm DP 2 (ν.restrict Ωp) ≤ ENNReal.ofReal ‖B.toContinuousLinearMap‖ *
      eLpNorm D 2 (volume.restrict V) := by
    rw [← hPre]
    exact eLpNorm_affinePullbackDerivative_le B c hMP hV.measurableSet hDV.aestronglyMeasurable
  have hNDrest := eLpNorm_mono_measure (p := 2) D hμV
  have hNDall : eLpNorm DP 2 (ν.restrict Ωp) ≤ ENNReal.ofReal ‖B.toContinuousLinearMap‖ *
      eLpNorm D 2 (volume.restrict Ω) := hNDV.trans (by gcongr)
  have hND := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hD.eLpNorm_ne_top) hNDall
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (norm_nonneg _)] at hND
  let T := surfaceTrace m (wallGradientSize g) (mul_nonneg (Real.sqrt_nonneg 2) hM0)
    hGrad (by norm_num : 0 ≤ (1 : ℝ)) ⟨_, hj⟩
  have hRt : ‖R T‖ ≤ ‖T‖ := (R.le_opNorm T).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hR (norm_nonneg T))
  have hRae : R T =ᵐ[ρ.restrict W] T := Lp.coeFn_LpToLpOfMeasureLeSMul (by simp) hρ T
  exact ⟨v, E, hv, hE, hU, hJ, hj, R T, hRae,
    hRt.trans (ht.trans (mul_le_mul_of_nonneg_left (add_le_add hNu hND) hC))⟩

end DropFormation.Manuscript.AppA.Lemma03RadialEndTrace
