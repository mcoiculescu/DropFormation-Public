import DropFormation.Manuscript.S07.Lemma02PeriodicWallRadialTrace
import DropFormation.Manuscript.S07.Lemma02PeriodicWallAction
import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Equivariance of the periodic wall trace

The physical orthogonal action carries the radial jet at one wall
parameter to the radial jet at its translated or reflected parameter.
Weak derivative uniqueness transports the full velocity gradient.
-/

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

namespace DropFormation.Manuscript.S07.Lemma02PeriodicWallTraceAction

open AppA.Lemma01PeriodicGraph AppA.Lemma01PeriodicH1Graph AppA.Lemma01Periodization
open AppA.Lemma03AffineTransport AppA.Lemma03EndExtension AppA.Lemma03LocalMollify
open AppA.Lemma03PhysicalH1 AppA.Lemma03WeakUniqueness
open AppB.Lemma01OrthogonalAction AppB.Lemma01PolarAverage AppC.Prop01GraphBoundary
open Lemma02PeriodicOrthogonalFields Lemma02PeriodicTractionLoad
open Lemma02PeriodicWallAction Lemma02PeriodicWallMeasure Lemma02PeriodicWallPolar
open Lemma02PeriodicWallRadialTrace

noncomputable section

private theorem weakDerivative_codomainIsometry {Ω : Set Cartesian}
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) {u : Cartesian → Cartesian}
    {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hD : WeakDerivative volume Ω u D) :
    WeakDerivative volume Ω (A ∘ u)
      (fun x => A.toContinuousLinearEquiv.toContinuousLinearMap.comp (D x)) := by
  intro e φ hφ hφc hφΩ
  change (∫ y in Ω, fderiv ℝ φ y e • A (u y)) = -(∫ y in Ω, φ y • A (D y e))
  simp_rw [← map_smul A]
  calc
    _ = A (∫ y in Ω, fderiv ℝ φ y e • u y) :=
      A.toLinearIsometry.integral_comp_comm _
    _ = -A (∫ y in Ω, φ y • D y e) := by rw [hD e φ hφ hφc hφΩ, map_neg]
    _ = _ := congrArg Neg.neg (A.toLinearIsometry.integral_comp_comm _).symm

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

omit [Fact (0 < L)] in
private theorem cutTube_orthogonal_preimage (hp : ∀ z, 0 < h z)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAxis : ∀ x, A x 2 = x 2) :
    A ⁻¹' cutTube h = cutTube h := by
  ext x
  have hSq := congrArg (fun r : ℝ => r ^ (2 : ℕ)) (A.norm_map x)
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hAxis] at hSq
  have hPerp : A x 0 ^ 2 + A x 1 ^ 2 = x 0 ^ 2 + x 1 ^ 2 := add_right_cancel hSq
  have hx : 0 < liftCircle L h (x 2) := hp _
  have hAx : 0 < liftCircle L h (A x 2) := hp _
  change (periodicProjection L (A x) ∈ tube h ∧ A x 2 ∈ Ioo 0 L) ↔
    periodicProjection L x ∈ tube h ∧ x 2 ∈ Ioo 0 L
  rw [mem_tube_iff hAx, mem_tube_iff hx]
  change (A x 0 ^ 2 + A x 1 ^ 2 < (liftCircle L h (A x 2)) ^ 2 ∧ A x 2 ∈ Ioo 0 L) ↔
    x 0 ^ 2 + x 1 ^ 2 < (liftCircle L h (x 2)) ^ 2 ∧ x 2 ∈ Ioo 0 L
  rw [hPerp, hAxis]

private theorem periodicGradient_orthogonal_covariance (hc : Continuous h)
    (hp : ∀ z, 0 < h z) (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (hAxis : ∀ x, A x 2 = x 2) (k : PeriodicSpace L → PeriodicSpace L)
    (hProject : ∀ x, periodicProjection L (A x) = k (periodicProjection L x))
    (w w' : periodicH1Graph hc)
    (hValue : (fun x => (w' : PeriodicSobolevJet h).fst (k x)) =ᵐ[volume.restrict (tube h)]
      fun x => A ((w : PeriodicSobolevJet h).fst x)) :
    ∀ᵐ x ∂volume.restrict (fundamentalTube h), ∀ e : Cartesian,
      gradientOperator (liftField L (w' : PeriodicSobolevJet h).snd (A x)) (A e) =
        A (gradientOperator (liftField L (w : PeriodicSobolevJet h).snd x) e) := by
  let Ω := cutTube h
  let ρ := (volume : Measure Cartesian).restrict Ω
  let v : Cartesian → Cartesian := liftField L (w : PeriodicSobolevJet h).fst
  let D : Cartesian → Cartesian →L[ℝ] Cartesian :=
    fun x => gradientOperator (liftField L (w : PeriodicSobolevJet h).snd x)
  let v' : Cartesian → Cartesian := liftField L (w' : PeriodicSobolevJet h).fst
  let D' : Cartesian → Cartesian →L[ℝ] Cartesian :=
    fun x => gradientOperator (liftField L (w' : PeriodicSobolevJet h).snd x)
  let B := A.toContinuousLinearEquiv
  let B₀ := B.toContinuousLinearMap
  have hOpen : IsOpen Ω := isOpen_cutTube hc
  have hPre : A ⁻¹' Ω = Ω := cutTube_orthogonal_preimage hp A hAxis
  have hAP : MeasurePreserving A ρ ρ := by
    change MeasurePreserving A (volume.restrict Ω) (volume.restrict Ω)
    have hPres := A.measurePreserving.restrict_preimage (s := Ω) hOpen.measurableSet
    rwa [hPre] at hPres
  have hP : MeasurePreserving (periodicProjection L) ρ (volume.restrict (tube h)) := by
    dsimp [ρ, Ω]
    rw [restrict_cutTube_eq_fundamentalTube]
    exact measurePreserving_periodicProjection_tube hc
  have hPullValue : v' ∘ A =ᵐ[ρ] A ∘ v := by
    filter_upwards [hP.quasiMeasurePreserving.ae_eq_comp hValue] with x hx
    simpa only [v, v', liftField, comp_apply, hProject] using hx
  have hWeak : WeakDerivative volume Ω v D :=
    weakDerivative_restrict (inter_subset_left : cutTube h ⊆ liftedTube h)
      (periodicH1Graph_weakDerivative hc w)
  have hWeak' : WeakDerivative volume Ω v' D' :=
    weakDerivative_restrict (inter_subset_left : cutTube h ⊆ liftedTube h)
      (periodicH1Graph_weakDerivative hc w')
  have hAffine : (affineChart B 0 : Cartesian → Cartesian) = A := by
    funext x
    simp [B]
  have hPull : WeakDerivative volume Ω (v' ∘ A) (fun x => (D' (A x)).comp B₀) := by
    have hMP : MeasurePreserving (affineChart B 0) volume volume := by
      rw [hAffine]
      exact A.measurePreserving
    have hWeakChart := weakDerivative_affinePullback B 0 hMP (Ω := Ω) hOpen.measurableSet hWeak'
    rw [hAffine, hPre] at hWeakChart
    have hGrad : affinePullbackDerivative B 0 D' = fun x => (D' (A x)).comp B₀ := by
      funext x
      change (D' (affineChart B 0 x)).comp B₀ = _
      rw [hAffine]
    rwa [hGrad] at hWeakChart
  have hMapped := weakDerivative_codomainIsometry A hWeak
  have hPull' := weakDerivative_congr hPull hPullValue EventuallyEq.rfl
  have hMemD : MemLp D 2 ρ :=
    gradientOperator.comp_memLp' ((Lp.memLp (w : PeriodicSobolevJet h).snd).comp_measurePreserving hP)
  have hMemD' : MemLp D' 2 ρ :=
    gradientOperator.comp_memLp' ((Lp.memLp (w' : PeriodicSobolevJet h).snd).comp_measurePreserving hP)
  have hD₁ : MemLp (fun x => (D' (A x)).comp B₀) 2 ρ :=
    ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian).flip B₀).comp_memLp'
      (hMemD'.comp_measurePreserving hAP)
  have hD₂ : MemLp (fun x => B₀.comp (D x)) 2 ρ :=
    ((ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian) B₀).comp_memLp' hMemD
  have hEq := weakDerivative_unique hOpen hPull' hMapped hD₁ hD₂
  change _ =ᵐ[volume.restrict (cutTube h)] _ at hEq
  rw [restrict_cutTube_eq_fundamentalTube] at hEq
  filter_upwards [hEq] with x hx e
  exact congrArg (fun Q : Cartesian →L[ℝ] Cartesian => Q e) hx

/-- Equivariance of the trace under an orthogonal action on the radial fibers. -/
theorem periodicWallTrace_orthogonal_covariance (hc : Continuous h)
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAxis : ∀ x, A x 2 = x 2)
    (a : WallParameter → WallParameter) (k : PeriodicSpace L → PeriodicSpace L)
    (hMeasure : MeasurePreserving a (periodicWallMeasure h) (periodicWallMeasure h))
    (hProject : ∀ x, periodicProjection L (A x) = k (periodicProjection L x))
    (hRadial : ∀ p s, radialLift h (a p, s) = A (radialLift h (p, s)))
    (hDirection : ∀ p, radialDirection (a p).1 = A (radialDirection p.1))
    (hAxial : ∀ p, (a p).2 = p.2)
    (w w' : periodicH1Graph hc)
    (hValue : (fun x => (w' : PeriodicSobolevJet h).fst (k x)) =ᵐ[volume.restrict (tube h)]
      fun x => A ((w : PeriodicSobolevJet h).fst x)) :
    (fun p => (periodicWallTrace hc hh hp).trace w' (a p)) =ᵐ[periodicWallMeasure h]
      fun p => A ((periodicWallTrace hc hh hp).trace w p) := by
  let : IsFiniteMeasure (radialBaseMeasure h) := isFiniteMeasure_radialBase hh.continuous
  obtain ⟨C, _, hWall⟩ := exists_periodicWallMeasure_le_radialBase hh hp
  let q : PeriodicSobolevJet h := w
  let q' : PeriodicSobolevJet h := w'
  have hV := (measurePreserving_radialPoint hc hh hp).quasiMeasurePreserving.ae_eq_comp hValue
  have hD := (measurePreserving_radialLift hh hp).quasiMeasurePreserving.ae
    (periodicGradient_orthogonal_covariance hc hp A hAxis k hProject w w' hValue)
  have hJet : ∀ᵐ z ∂(radialBaseMeasure h).prod unitRadialMeasure,
      radialJetValue q' (a z.1, z.2) = A (radialJetValue q z) := by
    filter_upwards [hV, hD] with z hzV hzD
    have he : radialPoint h (a z.1, z.2) = k (radialPoint h z) := by
      change periodicProjection L (radialLift h (a z.1, z.2)) =
        k (periodicProjection L (radialLift h z))
      exact (congrArg (periodicProjection L) (hRadial z.1 z.2)).trans
        (hProject (radialLift h z))
    have hValueZ : q'.fst (radialPoint h (a z.1, z.2)) = A (q.fst (radialPoint h z)) := by
      rw [he]
      exact hzV
    have hGradZ :
        gradientOperator (q'.snd (radialPoint h (a z.1, z.2))) (radialDirection (a z.1).1) =
          A (gradientOperator (q.snd (radialPoint h z)) (radialDirection z.1.1)) := by
      rw [hDirection]
      have hw := hzD (radialDirection z.1.1)
      change gradientOperator (q'.snd (periodicProjection L (A (radialLift h z))))
          (A (radialDirection z.1.1)) = _ at hw
      exact (congrArg (fun x => gradientOperator (q'.snd (periodicProjection L x))
        (A (radialDirection z.1.1))) (hRadial z.1 z.2)).trans hw
    simp only [radialJetValue, map_add, map_smul, hAxial, hValueZ, hGradZ]
  have hFiber : ∀ᵐ p ∂radialBaseMeasure h, radialTraceValue q' (a p) = A (radialTraceValue q p) := by
    filter_upwards [Measure.ae_ae_of_ae_prod hJet] with p hpJet
    unfold radialTraceValue
    exact (integral_congr_ae hpJet).trans (A.toLinearIsometry.integral_comp_comm _)
  have hTrace := periodicWallTrace_ae hc hh hp w
  have hTraceA := hMeasure.quasiMeasurePreserving.ae_eq_comp (periodicWallTrace_ae hc hh hp w')
  have hFiberWall := (Measure.absolutelyContinuous_of_le_smul hWall).ae_le hFiber
  filter_upwards [hTrace, hTraceA, hFiberWall] with p hp₀ hp₁ hp₂
  exact hp₁.trans (hp₂.trans (congrArg A hp₀.symm))

/-- The trace intertwines a rotation of two related physical weak jets. -/
theorem periodicWallTrace_rotation (hc : Continuous h)
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (φ : Real.Angle) (w w' : periodicH1Graph hc)
    (hValue : (fun x => (w' : PeriodicSobolevJet h).fst (periodicRotation L φ x))
        =ᵐ[volume.restrict (tube h)] fun x => rotation φ ((w : PeriodicSobolevJet h).fst x)) :
    (fun p => (periodicWallTrace hc hh hp).trace w' (angularWallAction (rotationAngleAction φ) p))
      =ᵐ[periodicWallMeasure h] fun p => rotation φ ((periodicWallTrace hc hh hp).trace w p) :=
  periodicWallTrace_orthogonal_covariance hc hh hp (rotation φ) (rotation_axial φ)
    (angularWallAction (rotationAngleAction φ)) (periodicRotation L φ)
    (measurePreserving_angularRotation_wall φ hh fun z => (hp z).le)
    (fun x => (periodicRotation_projection L φ x).symm)
    (fun p s => wallParam_angularRotation (fun z => s * liftCircle L h z) φ p)
    (fun p => wallParam_angularRotation (fun _ => 1) φ (p.1, 0))
    (fun _ => rfl) w w' hValue

/-- The trace intertwines reflection of two related physical weak jets. -/
theorem periodicWallTrace_reflection (hc : Continuous h)
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (w w' : periodicH1Graph hc)
    (hValue : (fun x => (w' : PeriodicSobolevJet h).fst (periodicReflection L x))
        =ᵐ[volume.restrict (tube h)] fun x => reflection ((w : PeriodicSobolevJet h).fst x)) :
    (fun p => (periodicWallTrace hc hh hp).trace w' (angularWallAction Neg.neg p))
      =ᵐ[periodicWallMeasure h] fun p => reflection ((periodicWallTrace hc hh hp).trace w p) :=
  periodicWallTrace_orthogonal_covariance hc hh hp reflection reflection_axial
    (angularWallAction Neg.neg) (periodicReflection L)
    (measurePreserving_angularReflection_wall hh fun z => (hp z).le)
    (fun x => (periodicReflection_projection L x).symm)
    (fun p s => wallParam_angularReflection (fun z => s * liftCircle L h z) p)
    (fun p => wallParam_angularReflection (fun _ => 1) (p.1, 0))
    (fun _ => rfl) w w' hValue

/-- The physical trace of an axisymmetric weak test has the corresponding
angular rotation and reflection symmetries. -/
theorem periodicWallTrace_equivariant (hc : Continuous h)
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (w : periodicH1Graph hc) (hValue : VelocityEquivariantAE h (w : PeriodicSobolevJet h).fst) :
    (∀ φ : Real.Angle, (fun p => (periodicWallTrace hc hh hp).trace w (angularWallAction (rotationAngleAction φ) p))
      =ᵐ[periodicWallMeasure h] fun p => rotation φ ((periodicWallTrace hc hh hp).trace w p)) ∧
    (fun p => (periodicWallTrace hc hh hp).trace w (angularWallAction Neg.neg p))
      =ᵐ[periodicWallMeasure h] fun p => reflection ((periodicWallTrace hc hh hp).trace w p) :=
  ⟨fun φ => periodicWallTrace_rotation hc hh hp φ w w (hValue.1 φ),
    periodicWallTrace_reflection hc hh hp w w hValue.2⟩

/-- Express trace covariance as equality in the physical wall L² space. -/
theorem periodicWallPull_trace_eq {hc : Continuous h} (T : PeriodicWallTrace hc)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) {a : WallParameter → WallParameter}
    (ha : MeasurePreserving a (periodicWallMeasure h) (periodicWallMeasure h))
    (w w' : periodicH1Graph hc)
    (hTrace : (fun p => T.trace w' (a p)) =ᵐ[periodicWallMeasure h] fun p => A (T.trace w p)) :
    periodicWallPull A ha (T.trace w') = T.trace w := by
  apply Lp.ext
  filter_upwards [periodicWallPull_ae A ha (T.trace w'), hTrace] with p hp₁ hp₂
  rw [hp₁, hp₂, A.symm_apply_apply]

private theorem integral_inner_eq_of_transport {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {a : X → X} (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (ha : MeasurePreserving a μ μ) (f v v' : Lp Cartesian 2 μ)
    (hForce : (fun x => f (a x)) =ᵐ[μ] fun x => A (f x))
    (hTest : (fun x => v' (a x)) =ᵐ[μ] fun x => A (v x)) :
    (∫ x, ⟪f x, v' x⟫_ℝ ∂μ) = ∫ x, ⟪f x, v x⟫_ℝ ∂μ := by
  let g := fun x => ⟪f x, v' x⟫_ℝ
  have hg : AEStronglyMeasurable g μ := (L2.integrable_inner (𝕜 := ℝ) f v').aestronglyMeasurable
  calc
    _ = ∫ x, g x ∂Measure.map a μ := by rw [ha.map_eq]
    _ = ∫ x, g (a x) ∂μ :=
      integral_map ha.measurable.aemeasurable (by rwa [ha.map_eq])
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hForce, hTest] with x hx₁ hx₂
      simp only [g, hx₁, hx₂, A.inner_map_map]

/-- Physical wall work is preserved by transport of the test against equivariant traction. -/
theorem integral_wallWork_eq {hc : Continuous h} (T : PeriodicWallTrace hc)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) {a : WallParameter → WallParameter}
    (ha : MeasurePreserving a (periodicWallMeasure h) (periodicWallMeasure h))
    (b : PeriodicWallLp h) (w w' : periodicH1Graph hc)
    (hTraction : (fun p => b (a p)) =ᵐ[periodicWallMeasure h] fun p => A (b p))
    (hTrace : (fun p => T.trace w' (a p)) =ᵐ[periodicWallMeasure h] fun p => A (T.trace w p)) :
    (∫ p, ⟪b p, T.trace w' p⟫_ℝ ∂periodicWallMeasure h) =
      ∫ p, ⟪b p, T.trace w p⟫_ℝ ∂periodicWallMeasure h :=
  integral_inner_eq_of_transport A ha b (T.trace w) (T.trace w') hTraction hTrace

private theorem periodicTractionLoad_eq_of_transport {hc : Continuous h} (T : PeriodicWallTrace hc)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) {a : WallParameter → WallParameter}
    {k : PeriodicSpace L → PeriodicSpace L}
    (ha : MeasurePreserving a (periodicWallMeasure h) (periodicWallMeasure h))
    (hk : MeasurePreserving k (volume.restrict (tube h)) (volume.restrict (tube h)))
    (F : PeriodicBulkLp h) (b : PeriodicWallLp h) (w w' : periodicH1Graph hc)
    (hBulk : (fun x => F (k x)) =ᵐ[volume.restrict (tube h)] fun x => A (F x))
    (hWall : (fun p => b (a p)) =ᵐ[periodicWallMeasure h] fun p => A (b p))
    (hValue : (fun x => (w' : PeriodicSobolevJet h).fst (k x))
      =ᵐ[volume.restrict (tube h)] fun x => A ((w : PeriodicSobolevJet h).fst x))
    (hTrace : (fun p => T.trace w' (a p)) =ᵐ[periodicWallMeasure h] fun p => A (T.trace w p)) :
    periodicTractionLoad T (F, b) w' = periodicTractionLoad T (F, b) w := by
  rw [periodicTractionLoad_apply, periodicTractionLoad_apply]
  exact congrArg₂ (· + ·)
    (integral_inner_eq_of_transport A hk F (w : PeriodicSobolevJet h).fst
      (w' : PeriodicSobolevJet h).fst hBulk hValue)
    (integral_wallWork_eq T A ha b w w' hWall hTrace)

/-- A physical rotation of the weak test preserves work against rotation-equivariant data. -/
theorem periodicTractionLoad_rotation_eq (hc : Continuous h)
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (φ : Real.Angle) (F : PeriodicBulkLp h) (b : PeriodicWallLp h) (w w' : periodicH1Graph hc)
    (hBulk : (fun x => F (periodicRotation L φ x)) =ᵐ[volume.restrict (tube h)]
      fun x => rotation φ (F x))
    (hWall : (fun p => b (angularWallAction (rotationAngleAction φ) p)) =ᵐ[periodicWallMeasure h]
      fun p => rotation φ (b p))
    (hValue : (fun x => (w' : PeriodicSobolevJet h).fst (periodicRotation L φ x))
      =ᵐ[volume.restrict (tube h)] fun x => rotation φ ((w : PeriodicSobolevJet h).fst x)) :
    periodicTractionLoad (periodicWallTrace hc hh hp) (F, b) w' =
      periodicTractionLoad (periodicWallTrace hc hh hp) (F, b) w :=
  periodicTractionLoad_eq_of_transport (periodicWallTrace hc hh hp) (rotation φ)
    (measurePreserving_angularRotation_wall φ hh fun z => (hp z).le)
    (measurePreserving_periodicRotation_tube hc φ) F b w w' hBulk hWall hValue
    (periodicWallTrace_rotation hc hh hp φ w w' hValue)

/-- Physical meridian reflection preserves work against reflection-equivariant data. -/
theorem periodicTractionLoad_reflection_eq (hc : Continuous h)
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (F : PeriodicBulkLp h) (b : PeriodicWallLp h) (w w' : periodicH1Graph hc)
    (hBulk : (fun x => F (periodicReflection L x)) =ᵐ[volume.restrict (tube h)]
      fun x => reflection (F x))
    (hWall : (fun p => b (angularWallAction Neg.neg p)) =ᵐ[periodicWallMeasure h]
      fun p => reflection (b p))
    (hValue : (fun x => (w' : PeriodicSobolevJet h).fst (periodicReflection L x))
      =ᵐ[volume.restrict (tube h)] fun x => reflection ((w : PeriodicSobolevJet h).fst x)) :
    periodicTractionLoad (periodicWallTrace hc hh hp) (F, b) w' =
      periodicTractionLoad (periodicWallTrace hc hh hp) (F, b) w :=
  periodicTractionLoad_eq_of_transport (periodicWallTrace hc hh hp) reflection
    (measurePreserving_angularReflection_wall hh fun z => (hp z).le)
    (measurePreserving_periodicReflection_tube hc) F b w w' hBulk hWall hValue
    (periodicWallTrace_reflection hc hh hp w w' hValue)

end

end DropFormation.Manuscript.S07.Lemma02PeriodicWallTraceAction
