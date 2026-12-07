import DropFormation.Definitions.AxisymmetricDivergence
import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.S02.Prop01Slab
import DropFormation.Manuscript.S02.Prop01StressDivergence
import DropFormation.Manuscript.S02.Prop01Shrink
import DropFormation.Manuscript.S02.Prop01Normalization
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The mass and axial force balances of Proposition 2.1

The cylindrical form of the slab argument first differentiates strict interior
sections. Passing to the wall uses only the continuous velocity and stress
traces, and the kinematic and traction conditions supply the wall terms.
-/

namespace DropFormation.Manuscript.S02.Prop01Balance

open Filter MeasureTheory Set
open scoped InnerProduct Manifold Topology

noncomputable section

/-- The moving-section formula is local to neighborhoods of the radial section. -/
private theorem hasDerivAt_interiorSection {b slope : ℝ → ℝ} {q : ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ)} (z : ℝ) (hb0 : 0 ≤ b z) (hU : IsOpen U)
    (hb : ∀ x, HasDerivAt b (slope x) x) (hs : Continuous slope)
    (hq : ContDiffOn ℝ 1 q U)
    (hSub : ({z} : Set ℝ) ×ˢ Icc 0 (b z) ⊆ U) :
    HasDerivAt (fun x => ∫ r in 0..b x, r * q (x, r))
      ((∫ r in 0..b z, r * fderiv ℝ q (z, r) (1, 0)) + b z * slope z * q (z, b z)) z := by
  let K := ({z} : Set ℝ) ×ˢ Icc 0 (b z)
  have hK : IsClosed K := isClosed_singleton.prod isClosed_Icc
  have hDisjoint : Disjoint Uᶜ K := disjoint_left.2 fun p hp hk => hp (hSub hk)
  obtain ⟨χ, hZero, hOne, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    (𝓘(ℝ, ℝ × ℝ)) hU.isClosed_compl hK hDisjoint (n := 1)
  let qExt (p : ℝ × ℝ) := χ p * q p
  have hχ : ContDiff ℝ 1 (fun p => χ p) := χ.contMDiff.contDiff
  have hExt : ContDiff ℝ 1 qExt := by
    rw [contDiff_iff_contDiffAt]
    intro p
    by_cases hp : p ∈ U
    · exact hχ.contDiffAt.mul (hq.contDiffAt (hU.mem_nhds hp))
    have hZero' : ∀ᶠ y in 𝓝 p, χ y = 0 :=
      hZero.filter_mono (nhds_le_nhdsSet (show p ∈ Uᶜ from hp))
    exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
      (hZero'.mono fun y hy => by simp [qExt, hy])
  have hd (p : ℝ × ℝ) : HasFDerivAt qExt (fderiv ℝ qExt p) p :=
    (hExt.differentiable (by simp) p).hasFDerivAt
  have hdd : Continuous (fderiv ℝ qExt) := hExt.continuous_fderiv (by simp)
  have hFormula := Prop01Slab.hasDerivAt_sectionIntegral z hb hs hd hdd
  obtain ⟨N, ⟨hN, hKN⟩, hχN⟩ := (hasBasis_nhdsSet K).mem_iff.mp hOne
  have hEqAt (p : ℝ × ℝ) (hp : p ∈ K) : qExt =ᶠ[𝓝 p] q :=
    mem_of_superset (hN.mem_nhds (hKN hp)) fun y hy => by
      have hχy : χ y = 1 := hχN hy
      simp [qExt, hχy]
  have hIntegral :
      (∫ r in 0..b z, r * fderiv ℝ qExt (z, r) (1, 0)) =
        ∫ r in 0..b z, r * fderiv ℝ q (z, r) (1, 0) := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hb0] at hr
    change r * fderiv ℝ qExt (z, r) (1, 0) = r * fderiv ℝ q (z, r) (1, 0)
    rw [(hEqAt (z, r) ⟨rfl, hr⟩).fderiv_eq]
  have hWall : qExt (z, b z) = q (z, b z) :=
    (hEqAt (z, b z) ⟨rfl, hb0, le_rfl⟩).self_of_nhds
  rw [hIntegral, hWall] at hFormula
  have hBc : Continuous b := continuous_iff_continuousAt.mpr fun x => (hb x).continuousAt
  let scale (p : ℝ × ℝ) := (p.1, b p.1 * p.2)
  have hScale : Continuous scale := by
    unfold scale
    fun_prop
  have hBox : ({z} : Set ℝ) ×ˢ Icc 0 1 ⊆ scale ⁻¹' N := by
    rintro ⟨x, t⟩ ⟨hx, ht⟩
    change x = z at hx
    subst x
    exact hKN ⟨rfl, mul_nonneg hb0 ht.1, by
      simpa using mul_le_mul_of_nonneg_left ht.2 hb0⟩
  obtain ⟨A, B, hA, _, hzA, hB, hAB⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_Icc (hN.preimage hScale) hBox
  refine hFormula.congr_of_eventuallyEq
    (mem_of_superset (hA.mem_nhds (hzA (mem_singleton z))) fun x hx => ?_)
  have hEq (t : ℝ) (ht : t ∈ Icc 0 1) : q (x, b x * t) = qExt (x, b x * t) := by
    have hOne' : χ (x, b x * t) = 1 :=
      hχN (show scale (x, t) ∈ N from hAB (show (x, t) ∈ A ×ˢ B from ⟨hx, hB ht⟩))
    simp [qExt, hOne']
  have hRescale (f : ℝ → ℝ) :
      (∫ r in 0..b x, r * f r) = b x * ∫ t in 0..1, (b x * t) * f (b x * t) := by
    symm
    simpa only [smul_eq_mul, mul_zero, mul_one] using
      intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1) (fun r => r * f r) (b x)
  change (∫ r in 0..b x, r * q (x, r)) = ∫ r in 0..b x, r * qExt (x, r)
  rw [hRescale (fun r => q (x, r)), hRescale (fun r => qExt (x, r))]
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] at ht
  change (b x * t) * q (x, b x * t) = (b x * t) * qExt (x, b x * t)
  rw [hEq t ht]


private def meridianCoordinates (p : ℝ × ℝ) : Cartesian :=
  meridianPoint p.2 p.1

private theorem contDiff_meridianCoordinates : ContDiff ℝ 1 meridianCoordinates := by
  have heq : meridianCoordinates = fun p : ℝ × ℝ =>
      p.2 • (EuclideanSpace.single 0 1 : Cartesian) + p.1 • (EuclideanSpace.single 2 1 : Cartesian) := by
    funext p
    ext i
    fin_cases i <;> simp [meridianCoordinates, meridianPoint]
  rw [heq]
  exact (contDiff_snd.smul contDiff_const).add (contDiff_fst.smul contDiff_const)

private theorem meridianPoint_mem_liftedTube {L : ℝ} {h : AddCircle L → ℝ}
    {r z : ℝ} (hr : 0 ≤ r) (hh : r < liftCircle L h z) :
    meridianPoint r z ∈ liftedTube h := by
  change ‖(periodicProjection L (meridianPoint r z)).1‖ < liftCircle L h z
  rwa [norm_transverse_meridian, abs_of_nonneg hr]

private theorem meridianPoint_mem_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ}
    (hh : Continuous h) (hpos : ∀ z, 0 < h z) {r z : ℝ}
    (hr : 0 ≤ r) (hWall : r ≤ liftCircle L h z) :
    meridianPoint r z ∈ liftedClosedTube h := by
  change periodicProjection L (meridianPoint r z) ∈ closure (tube h)
  rw [closure_eq_self_union_frontier, ← surface, surface_eq_radiusGraph hh hpos]
  change ‖(periodicProjection L (meridianPoint r z)).1‖ < liftCircle L h z ∨
    ‖(periodicProjection L (meridianPoint r z)).1‖ = liftCircle L h z
  rw [norm_transverse_meridian, abs_of_nonneg hr]
  exact lt_or_eq_of_le hWall

private theorem continuousOn_meridianComponent {L : ℝ} {h : AddCircle L → ℝ}
    {v : Cartesian → Cartesian} (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    (hv : ContinuousOn v (liftedClosedTube h)) (i : Fin 3) :
    ContinuousOn (fun p : ℝ × ℝ => v (meridianPoint p.2 p.1) i)
      {p | 0 ≤ p.2 ∧ p.2 ≤ liftCircle L h p.1} := by
  refine (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i).continuous.comp_continuousOn
    (hv.comp contDiff_meridianCoordinates.continuous.continuousOn ?_)
  intro p hp
  exact meridianPoint_mem_liftedClosedTube hh hpos hp.1 hp.2

/-- Differentiation on a strict interior section using cylindrical divergence. -/
private theorem hasDerivAt_strictSection {L : ℝ} {h : AddCircle L → ℝ}
    {v : Cartesian → Cartesian} (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    (hv : ContDiffOn ℝ 1 v (liftedTube h))
    (hb : ContDiff ℝ 1 (liftCircle L h))
    (hDiv : ∀ z r, 0 ≤ r → r < liftCircle L h z →
      HasDerivAt (fun t => t * v (meridianPoint t z) 0)
        (-(r * deriv (fun x => v (meridianPoint r x) 2) z)) r)
    {c : ℝ} (hc : c ∈ Ioo (0 : ℝ) 1) (z : ℝ) :
    HasDerivAt (fun x => ∫ r in 0..c * liftCircle L h x, r * v (meridianPoint r x) 2)
      (-(c * liftCircle L h z * v (meridianPoint (c * liftCircle L h z) z) 0) +
        c * liftCircle L h z * (c * deriv (liftCircle L h) z) *
          v (meridianPoint (c * liftCircle L h z) z) 2) z := by
  let U := meridianCoordinates ⁻¹' liftedTube h
  let q (p : ℝ × ℝ) := v (meridianCoordinates p) 2
  let R (r : ℝ) := r * v (meridianPoint r z) 0
  let b := fun x => c * liftCircle L h x
  let slope := fun x => c * deriv (liftCircle L h) x
  have hU : IsOpen U :=
    (isOpen_liftedTube hh).preimage contDiff_meridianCoordinates.continuous
  have hb0 : 0 ≤ b z := mul_nonneg hc.1.le (hpos _).le
  have hbz : b z < liftCircle L h z := by
    have hPos : 0 < liftCircle L h z := hpos (z : AddCircle L)
    simpa only [b, one_mul] using mul_lt_mul_of_pos_right hc.2 hPos
  have hq : ContDiffOn ℝ 1 q U :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp_contDiffOn
      (hv.comp contDiff_meridianCoordinates.contDiffOn (mapsTo_preimage _ _))
  have hDer (x : ℝ) : HasDerivAt b (slope x) x :=
    ((hb.differentiable (by simp)) x).hasDerivAt.const_mul c
  have hS : Continuous slope :=
    continuous_const.mul (hb.continuous_deriv_one)
  have hInto {r : ℝ} (hr : r ∈ Icc 0 (b z)) : (z, r) ∈ U :=
    meridianPoint_mem_liftedTube hr.1 (hr.2.trans_lt hbz)
  have hSub : ({z} : Set ℝ) ×ˢ Icc 0 (b z) ⊆ U := by
    rintro ⟨x, r⟩ ⟨hx, hr⟩
    change x = z at hx
    subst x
    exact hInto hr
  have hSection := hasDerivAt_interiorSection z hb0 hU hDer hS hq hSub
  have hR : ContinuousOn R (Icc 0 (b z)) := by
    have hC : Continuous (fun r : ℝ => meridianPoint r z) :=
      contDiff_meridianCoordinates.continuous.comp (continuous_const.prodMk continuous_id)
    have hV : ContinuousOn (fun r : ℝ => v (meridianPoint r z)) (Icc 0 (b z)) :=
      hv.continuousOn.comp hC.continuousOn fun r hr => hInto hr
    exact continuous_id.continuousOn.mul
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).continuous.comp_continuousOn hV)
  have hContinuousDerivative : ContinuousOn (fderiv ℝ q) U :=
    hq.continuousOn_fderiv_of_isOpen hU (by simp)
  have hInt : IntervalIntegrable (fun r => r * fderiv ℝ q (z, r) (1, 0)) volume 0 (b z) := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hb0]
    exact continuous_id.continuousOn.mul
      ((hContinuousDerivative.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun r hr => hInto hr)).clm_apply continuousOn_const)
  have hRadial (r : ℝ) (hr : r ∈ Ioo 0 (b z)) :
      HasDerivAt R (-(r * fderiv ℝ q (z, r) (1, 0))) r := by
    have hDq : HasFDerivAt q (fderiv ℝ q (z, r)) (z, r) :=
      ((hq.contDiffAt (hU.mem_nhds
      (hInto (Ioo_subset_Icc_self hr)))).differentiableAt (by simp)).hasFDerivAt
    have hInput := (hasDerivAt_id z).prodMk (hasDerivAt_const z r)
    have hAxial : deriv (fun x => v (meridianPoint r x) 2) z =
        fderiv ℝ q (z, r) (1, 0) := by
      change deriv (q ∘ fun x : ℝ => (x, r)) z = _
      exact (hDq.comp_hasDerivAt z hInput).deriv
    rw [← hAxial]
    exact hDiv z r hr.1.le (hr.2.trans hbz)
  have hBoundary :
      (∫ r in 0..b z, -(r * fderiv ℝ q (z, r) (1, 0))) = R (b z) := by
    simpa only [R, zero_mul, sub_zero] using
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb0 hR hRadial hInt.neg
  rw [intervalIntegral.integral_neg] at hBoundary
  rw [neg_eq_iff_eq_neg.mp hBoundary] at hSection
  exact hSection

/-- Cartesian coordinates of the section at axial label z. -/
def sectionPoint (x : Transverse) (z : ℝ) : Cartesian :=
  WithLp.toLp 2 ![x 0, x 1, z]

/-- Axial component integrated over the physical cross-section of the tube. -/
def axialSectionIntegral {L : ℝ} (h : AddCircle L → ℝ) (v : Cartesian → Cartesian)
    (z : ℝ) : ℝ :=
  ∫ x in Metric.ball (0 : Transverse) (liftCircle L h z), v (sectionPoint x z) 2

/-- The axial velocity section integral in the volume balance. -/
def sectionFlux {L : ℝ} (h : AddCircle L → ℝ) (u : Velocity L) : ℝ → ℝ :=
  axialSectionIntegral h (liftField L u)

theorem sectionFlux_eq_disc {L : ℝ} (h : AddCircle L → ℝ) (u : Velocity L) (z : ℝ) :
    sectionFlux h u z =
      ∫ x in Metric.ball (0 : Transverse) (liftCircle L h z),
        axialVelocity u (x, (z : AddCircle L)) := by
  have hProj (x : Transverse) :
      periodicProjection L (sectionPoint x z) = (x, (z : AddCircle L)) := by
    apply Prod.ext
    · ext i
      fin_cases i <;> rfl
    · rfl
  simp only [sectionFlux, axialSectionIntegral, liftField, Function.comp_apply, hProj, axialVelocity]

private theorem axialSectionIntegral_eq_meridian {L : ℝ} {h : AddCircle L → ℝ}
    {v : Cartesian → Cartesian} (hpos : ∀ z, 0 < h z)
    (hAxis : CartesianAxisymmetricOn (liftedTube h) v) (z : ℝ) :
    axialSectionIntegral h v z =
      (2 * Real.pi) * ∫ r in 0..liftCircle L h z, r * v (meridianPoint r z) 2 := by
  unfold axialSectionIntegral
  have hRadius : 0 ≤ liftCircle L h z := (hpos (z : AddCircle L)).le
  rw [← Prop01Slab.integral_radialEuclideanDisc (fun r => v (meridianPoint r z) 2) hRadius]
  apply setIntegral_congr_fun Metric.isOpen_ball.measurableSet
  intro x hx
  have hNorm : ‖x‖ < liftCircle L h z := by
    simpa only [Metric.mem_ball, dist_zero_right] using hx
  exact cartesianAxisymmetric_axial_eq_meridian hAxis
    (meridianPoint_mem_liftedTube (h := h) (norm_nonneg x) hNorm)


/-- Apply the shrink-to-wall limit and multiply by the azimuthal measure. -/
private theorem hasDerivAt_axialSectionIntegral {L : ℝ} {h : AddCircle L → ℝ}
    {v : Cartesian → Cartesian} (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    (hb : ContDiff ℝ 1 (liftCircle L h))
    (hv : ContDiffOn ℝ 1 v (liftedTube h))
    (hvClosure : ContinuousOn v (liftedClosedTube h))
    (hAxis : CartesianAxisymmetricOn (liftedTube h) v)
    (hDiv : ∀ z r, 0 ≤ r → r < liftCircle L h z →
      HasDerivAt (fun t => t * v (meridianPoint t z) 0)
        (-(r * deriv (fun x => v (meridianPoint r x) 2) z)) r)
    (z : ℝ) :
    HasDerivAt (axialSectionIntegral h v) ((2 * Real.pi) *
      (-(liftCircle L h z * v (meridianPoint (liftCircle L h z) z) 0) +
        liftCircle L h z * deriv (liftCircle L h) z *
          v (meridianPoint (liftCircle L h z) z) 2)) z := by
  rw [show axialSectionIntegral h v = _ from
    funext (axialSectionIntegral_eq_meridian hpos hAxis)]
  exact (Prop01Shrink.hasDerivAt_sectionIntegral_of_shrunk hb.continuous
    hb.continuous_deriv_one (fun x => hpos (x : AddCircle L))
    (continuousOn_meridianComponent hh hpos hvClosure 2)
    (continuousOn_meridianComponent hh hpos hvClosure 0)
    (fun c hc x => hasDerivAt_strictSection hh hpos hv hb hDiv hc x) z).const_mul (2 * Real.pi)

theorem sectionFlux_periodic {L : ℝ} {h : AddCircle L → ℝ} (u : Velocity L) :
    Function.Periodic (sectionFlux h u) L := by
  intro z
  rw [sectionFlux_eq_disc, sectionFlux_eq_disc, liftCircle_periodic h z]
  simp only [AddCircle.coe_add_period]

/-- The axial velocity normalization fixes the integration constant of the section flux. -/
theorem sectionFlux_integral_eq_zero {L η γ : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    {u : Velocity L} {p : Pressure L} (hh : Continuous h) (hs : ClassicalStokes η γ h u p) :
    (∫ z in 0..L, sectionFlux h u z) = 0 := by
  simpa only [sectionFlux_eq_disc] using Prop01Normalization.integral_sectionFlux_eq_zero hh hs

/-- Incompressibility and the wall velocity give the mass flux derivative. -/
theorem hasDerivAt_sectionFlux {L η γ : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} {p : Pressure L} (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    (hb : ContDiff ℝ 1 (liftCircle L h)) (hs : ClassicalStokes η γ h u p) (z : ℝ) :
    HasDerivAt (sectionFlux h u) (-(2 * Real.pi * liftCircle L h z * kinematicVelocity h u z)) z := by
  have hAxis : CartesianAxisymmetricOn (liftedTube h) (liftField L u) :=
    fun x hx θ => liftField_cartesianAxisymmetricOn hs.axisymmetric x (subset_closure hx) θ
  have hDiv (x r : ℝ) (hr : 0 ≤ r) (hIn : r < liftCircle L h x) :=
    hs.hasDerivAt_mul_meridianRadial hh hr hIn
  have hd := hasDerivAt_axialSectionIntegral hh hpos hb (hs.velocityInterior.of_le (by norm_num))
    hs.velocityClosure.continuousOn hAxis hDiv z
  have hKin : kinematicVelocity h u z =
      liftField L u (meridianPoint (liftCircle L h z) z) 0 -
        deriv (liftCircle L h) z * liftField L u (meridianPoint (liftCircle L h z) z) 2 := by
    change radialVelocity u (periodicProjection L (meridianPoint (liftCircle L h z) z)) - _ = _
    have hRadius : 0 < liftCircle L h z := hpos (z : AddCircle L)
    rw [radialVelocity_meridian u hRadius z]
    rfl
  change HasDerivAt (axialSectionIntegral h (liftField L u)) _ z
  refine hd.congr_deriv ?_
  rw [hKin]
  ring

/-- The axial stress column with the same gradient trace as in the traction condition. -/
def axialStressColumn {L : ℝ} (η : ℝ) (h : AddCircle L → ℝ)
    (u : Velocity L) (p : Pressure L) (x : Cartesian) : Cartesian :=
  stress η (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)
    (EuclideanSpace.single 2 1)

/-- The total axial force, including the surface force at the section boundary. -/
def axialForce {L : ℝ} (η γ : ℝ) (h : AddCircle L → ℝ) (u : Velocity L) (p : Pressure L)
    (z : ℝ) : ℝ :=
  axialSectionIntegral h (axialStressColumn η h u p) z +
    (2 * Real.pi * γ) * (liftCircle L h z / Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))

private theorem adjoint_stress (η p : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    (stress η p A).adjoint = stress η p A := by
  have hSmul (a : ℝ) (B : Cartesian →L[ℝ] Cartesian) :
      (a • B).adjoint = a • B.adjoint := by simp
  simp only [stress, strain, map_add, hSmul, ContinuousLinearMap.adjoint_id,
    ContinuousLinearMap.adjoint_adjoint, add_comm]

/-- At the wall, axial traction is the axial stress column paired with the normal. -/
private theorem axialStressColumn_wall {L η γ : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} {p : Pressure L} (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    (hs : ClassicalStokes η γ h u p) (z : ℝ) :
    let r := liftCircle L h z
    let v := axialStressColumn η h u p (meridianPoint r z)
    let w := Real.sqrt (1 + deriv (liftCircle L h) z ^ 2)
    v 0 - deriv (liftCircle L h) z * v 2 =
      -(γ * w * curvature h z * (-(deriv (liftCircle L h) z) / w)) := by
  dsimp only
  let r := liftCircle L h z
  let s := deriv (liftCircle L h) z
  let w := Real.sqrt (1 + s ^ 2)
  let x := meridianPoint r z
  let n := outwardNormal h (periodicProjection L x).1 z
  let S := stress η (liftField L p x) (fderivWithin ℝ (liftField L u) (liftedClosedTube h) x)
  let v := S (EuclideanSpace.single 2 1)
  have hr : 0 < r := hpos (z : AddCircle L)
  have hw : 0 < w := Real.sqrt_pos.2 (by positivity)
  have hx : x ∈ liftedSurface h := by
    change periodicProjection L x ∈ surface h
    rw [surface_eq_radiusGraph hh hpos]
    change ‖(periodicProjection L (meridianPoint r z)).1‖ = r
    rw [norm_transverse_meridian, abs_of_pos hr]
  have hT : S n = (-γ * curvature h z) • n := hs.traction x hx
  have hCoord : (S n) 2 = (-γ * curvature h z) * n 2 :=
    congrArg (fun y : Cartesian => y 2) hT
  have hAdj := S.adjoint_inner_left (EuclideanSpace.single 2 1) n
  rw [show S.adjoint = S from adjoint_stress _ _ _, EuclideanSpace.inner_single_right,
    EuclideanSpace.inner_eq_star_dotProduct] at hAdj
  have hPair : (S n) 2 = n 0 * v 0 + n 1 * v 1 + n 2 * v 2 := by
    simpa [v, dotProduct, Fin.sum_univ_three, mul_comm] using hAdj
  have hn0 : n 0 = 1 / w := by
    change (r / r) / w = 1 / w
    rw [div_self hr.ne']
  have hn1 : n 1 = 0 := by
    change (0 / r) / w = 0
    rw [zero_div, zero_div]
  have hn2 : n 2 = -s / w := rfl
  change v 0 - s * v 2 = -(γ * w * curvature h z * (-s / w))
  rw [hPair, hn0, hn1, hn2] at hCoord
  field_simp [hw.ne'] at hCoord ⊢
  linear_combination hCoord


/-- The derivative of the total axial force after using the stress divergence theorem. -/
private theorem hasDerivAt_axialForce_of_meridian {L η γ : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} {p : Pressure L} (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    (hb : ContDiff ℝ 2 (liftCircle L h)) (hs : ClassicalStokes η γ h u p)
    (hv : ContDiffOn ℝ 1 (axialStressColumn η h u p) (liftedTube h))
    (hvClosure : ContinuousOn (axialStressColumn η h u p) (liftedClosedTube h))
    (hAxis : CartesianAxisymmetricOn (liftedTube h) (axialStressColumn η h u p))
    (hDiv : ∀ z r, 0 ≤ r → r < liftCircle L h z →
      HasDerivAt (fun t => t * axialStressColumn η h u p (meridianPoint t z) 0)
        (-(r * deriv (fun x => axialStressColumn η h u p (meridianPoint r x) 2) z)) r)
    (z : ℝ) :
    HasDerivAt (axialForce η γ h u p) 0 z := by
  have hRadius : ContDiff ℝ 1 (liftCircle L h) := hb.of_le (by norm_num)
  have hSlope : ContDiff ℝ 1 (deriv (liftCircle L h)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hb |>.2.2
  have hSection := hasDerivAt_axialSectionIntegral hh hpos hRadius hv hvClosure hAxis hDiv z
  have hCapillary := Prop01Slab.hasDerivAt_capillaryRadius (hpos (z : AddCircle L))
    ((hRadius.differentiable (by simp) z).hasDerivAt)
    ((hSlope.differentiable (by simp) z).hasDerivAt)
  have hWall := axialStressColumn_wall hh hpos hs z
  dsimp only at hCapillary hWall
  have hd := hSection.add (hCapillary.const_mul (2 * Real.pi * γ))
  refine hd.congr_deriv ?_
  change (2 * Real.pi) * _ + (2 * Real.pi * γ) * _ = 0
  rw [show -(liftCircle L h z * axialStressColumn η h u p (meridianPoint (liftCircle L h z) z) 0) +
      liftCircle L h z * deriv (liftCircle L h) z *
        axialStressColumn η h u p (meridianPoint (liftCircle L h z) z) 2 =
      -(liftCircle L h z) *
        (axialStressColumn η h u p (meridianPoint (liftCircle L h z) z) 0 -
          deriv (liftCircle L h) z *
            axialStressColumn η h u p (meridianPoint (liftCircle L h z) z) 2) by ring, hWall]
  unfold curvature
  ring


/-- The complete axial force has zero axial derivative at each section. -/
theorem hasDerivAt_axialForce {L η γ : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} {p : Pressure L} (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    (hb : ContDiff ℝ 2 (liftCircle L h)) (hs : ClassicalStokes η γ h u p) (z : ℝ) :
    HasDerivAt (axialForce η γ h u p) 0 z := by
  let v := axialStressColumn η h u p
  have hRadiusDiff := hb.differentiable (by norm_num)
  have hv : ContDiffOn ℝ 1 v (liftedTube h) :=
    Prop01StressDivergence.classicalStokes_axialStress_closedGradient_contDiffOn hh hs
  have hvC : ContinuousOn v (liftedClosedTube h) :=
    Prop01StressDivergence.classicalStokes_axialStress_closedGradient_continuousOn
      hh hpos hRadiusDiff hs
  have hAxis : CartesianAxisymmetricOn (liftedTube h) v :=
    fun _ hx θ => Prop01StressDivergence.classicalStokes_axialStress_closedGradient_rotation
      hh hpos hRadiusDiff hs (subset_closure hx) θ
  have hDiv (z r : ℝ) (hr : 0 ≤ r) (hIn : r < liftCircle L h z) :
      HasDerivAt (fun t => t * v (meridianPoint t z) 0)
        (-(r * deriv (fun x => v (meridianPoint r x) 2) z)) r := by
    have hx : meridianPoint r z ∈ liftedTube h := meridianPoint_mem_liftedTube hr hIn
    have hOpen := isOpen_liftedTube hh
    have hd : DifferentiableAt ℝ v (meridianPoint r z) :=
      ((hv.contDiffAt (hOpen.mem_nhds hx)).differentiableAt (by simp))
    have hDivergence : divergenceOf (fderiv ℝ v (meridianPoint r z)) = 0 := by
      rw [← fderivWithin_of_isOpen hOpen hx]
      exact Prop01StressDivergence.classicalStokes_axialStress_closedGradient_divergence hh hs hx
    have hAx := (hasDerivAt_meridianAxialCartesian hd.hasFDerivAt).deriv
    have hRad := hasDerivAt_mul_meridianRadialCartesian hAxis hx hd.hasFDerivAt
    simpa only [hDivergence, mul_zero, zero_sub, hAx] using hRad
  exact hasDerivAt_axialForce_of_meridian hh hpos hb hs hv hvC hAxis hDiv z

/-- Axial force does not depend on the position of the disc section. -/
theorem axialForce_eq {L η γ : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} {p : Pressure L} (hh : Continuous h) (hpos : ∀ z, 0 < h z)
    (hb : ContDiff ℝ 2 (liftCircle L h)) (hs : ClassicalStokes η γ h u p) (z w : ℝ) :
    axialForce η γ h u p z = axialForce η γ h u p w :=
  is_const_of_deriv_eq_zero
    (fun x => (hasDerivAt_axialForce hh hpos hb hs x).differentiableAt)
    (fun x => (hasDerivAt_axialForce hh hpos hb hs x).deriv) z w


end

end DropFormation.Manuscript.S02.Prop01Balance
