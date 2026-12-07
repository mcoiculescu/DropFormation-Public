import DropFormation.Manuscript.AppA.Lemma02PeriodicCutCompact
import DropFormation.Manuscript.AppA.Lemma02PeriodicOrthogonal
import DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalWeakTraction

/-!
The equivariant zero-axial subspace is orthogonal to every periodic rigid
field. A half-turn cancels the horizontal translations in the rigid pairing,
and a meridian reflection cancels the axial rotation.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicEquivariantKorn

open MeasureTheory Set
open AppA.Lemma01PeriodicAxialMode AppA.Lemma01PeriodicGraph AppA.Lemma01PeriodicH1Graph
open AppA.Lemma01PeriodicInverse
open AppA.Lemma01ZeroTraceGraph AppA.Lemma02Korn AppA.Lemma02PeriodicCutCompact
open AppA.Lemma02PeriodicFirstKorn
open AppA.Lemma02PeriodicOrthogonal AppA.Lemma02WeakH1Closed
open AppB.Lemma01OrthogonalAction
open Lemma02PeriodicAveraging Lemma02PeriodicOrthogonalFields
open Lemma02PeriodicOrthogonalWeakTraction Lemma02PeriodicStrain Lemma02PeriodicWeakTraction
open scoped ENNReal InnerProductSpace

noncomputable section

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}

private def rigidRepresentative (a : ℝ) (b : Cartesian) (p : PeriodicSpace L) : Cartesian :=
  WithLp.toLp 2 ![b 0 - a * p.1 1, b 1 + a * p.1 0, b 2]

omit [Fact (0 < L)] in
private theorem rigidRepresentative_projection (B : Cartesian →L[ℝ] Cartesian)
    (b : Cartesian) (hB : strain B = 0) (hAxis : B (EuclideanSpace.single 2 1) = 0)
    (x : Cartesian) :
    rigidRepresentative (B (EuclideanSpace.single 0 1) 1) b (periodicProjection L x) = B x + b := by
  let e (i : Fin 3) : Cartesian := EuclideanSpace.single i 1
  have hSkew (i j : Fin 3) : B (e j) i + B (e i) j = 0 := by
    have he := strain_entry B i j
    change strain B (e j) i = (B (e j) i + B (e i) j) / 2 at he
    rw [hB] at he
    simp only [zero_apply, PiLp.zero_apply] at he
    linarith
  have hAx (i : Fin 3) : B (e 2) i = 0 := by
    change B (EuclideanSpace.single 2 1) i = 0
    rw [hAxis, PiLp.zero_apply]
  have hDiag (i : Fin 3) : B (e i) i = 0 := by linarith [hSkew i i]
  have h01 : B (e 1) 0 = - B (e 0) 1 := by linarith [hSkew 0 1]
  have h20 : B (e 0) 2 = 0 := by linarith [hSkew 2 0, hAx 0]
  have h21 : B (e 1) 2 = 0 := by linarith [hSkew 2 1, hAx 1]
  have hx : (∑ i, x i • e i) = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, e] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  have hEntry (i : Fin 3) : B x i = x 0 * B (e 0) i + x 1 * B (e 1) i := by
    conv_lhs => rw [← hx, map_sum, Fin.sum_univ_three]
    simp [PiLp.add_apply, PiLp.smul_apply, hAx]
  ext i
  fin_cases i
  · change b 0 - B (e 0) 1 * x 1 = B x 0 + b 0
    rw [hEntry, hDiag, h01]
    ring
  · change b 1 + B (e 0) 1 * x 0 = B x 1 + b 1
    rw [hEntry, hDiag]
    ring
  · change b 2 = B x 2 + b 2
    rw [hEntry, h20, h21]
    ring

omit [Fact (0 < L)] in
private theorem continuous_rigidRepresentative (a : ℝ) (b : Cartesian) :
    Continuous (rigidRepresentative (L := L) a b) := by
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
  have hX (i : Fin 2) : Continuous (fun p : PeriodicSpace L ↦ p.1 i) :=
    (PiLp.continuous_apply 2 _ i).comp continuous_fst
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const.sub (continuous_const.mul (hX 1))
  · exact continuous_const.add (continuous_const.mul (hX 0))
  · exact continuous_const

private theorem rigidVelocity_representative (hc : Continuous h) (r : PeriodicRigidVelocity hc) :
    ∃ (a : ℝ) (b : Cartesian),
      r.val =ᵐ[volume.restrict (tube h)] rigidRepresentative a b := by
  obtain ⟨B, b, hB, hAxis, hCut⟩ := r.property
  let a := B (EuclideanSpace.single 0 1) 1
  refine ⟨a, b, ?_⟩
  have hP := measurePreserving_periodicProjection_cut hc
  have hAE : ∀ᵐ y ∂(Measure.map (periodicProjection L) (volume.restrict (cutTube h))),
      (r.val : PeriodicSpace L → Cartesian) y = rigidRepresentative a b y := by
    rw [ae_map_iff hP.measurable.aemeasurable (measurableSet_eq_fun
      (Lp.stronglyMeasurable r.val).measurable (continuous_rigidRepresentative a b).measurable)]
    filter_upwards [cutLp_ae hc r.val, hCut] with x hx₁ hx₂
    change liftField L r.val x = rigidRepresentative a b (periodicProjection L x)
    exact hx₁.symm.trans (hx₂.trans (rigidRepresentative_projection B b hB hAxis x).symm)
  rwa [hP.map_eq] at hAE

private theorem integral_precomp_measurePreserving {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {g : X → X} {F : X → ℝ} (hg : MeasurePreserving g μ μ)
    (hF : Integrable F μ) : (∫ x, F (g x) ∂μ) = ∫ x, F x ∂μ := by
  have hFm : AEStronglyMeasurable F (Measure.map g μ) := by
    rw [hg.map_eq]
    exact hF.aestronglyMeasurable
  rw [← integral_map hg.measurable.aemeasurable hFm, hg.map_eq]

omit [Fact (0 < L)] in
private theorem rigidRepresentative_pairing_sum (a : ℝ) (b v : Cartesian) (p : PeriodicSpace L) :
    let θ := (Real.pi : Real.Angle)
    let R := periodicRotation L θ
    let S := periodicReflection L
    let F := rigidRepresentative a b
    ⟪F p, v⟫_ℝ + ⟪F (R p), rotation θ v⟫_ℝ + ⟪F (S p), reflection v⟫_ℝ +
      ⟪F (R (S p)), rotation θ (reflection v)⟫_ℝ = 4 * (b 2 * v 2) := by
  have hS₀ (x : PeriodicSpace L) : (periodicReflection L x).1 0 = x.1 0 := rfl
  have hS₁ (x : PeriodicSpace L) : (periodicReflection L x).1 1 = -x.1 1 := rfl
  dsimp only
  simp [rigidRepresentative, PiLp.inner_apply, Fin.sum_univ_three,
    periodicRotation_real, rotation_real, rotateTransverse, rotateCartesian, reflection_apply,
    Real.sin_pi, Real.cos_pi, hS₀, hS₁]; ring

set_option maxHeartbeats 1300000 in
/-- Pairing an equivariant velocity against a rigid periodic field depends only
on the axial translation part of that rigid field. -/
theorem inner_periodicRigid_eq_axialIntegral (hc : Continuous h) (w : periodicH1Graph hc)
    (hw : VelocityEquivariantAE h (w : PeriodicSobolevJet h).fst) (r : PeriodicRigidVelocity hc) :
    ∃ c : ℝ, ⟪r.val, periodicValueProjection hc w⟫_ℝ = c * periodicAxialIntegral hc w := by
  obtain ⟨a, b, hr⟩ := rigidVelocity_representative hc r
  use b 2
  let μ := volume.restrict (tube h)
  let u := periodicValueProjection hc w
  let F := rigidRepresentative (L := L) a b
  let g (p : PeriodicSpace L) := ⟪F p, u p⟫_ℝ
  let θ := (Real.pi : Real.Angle)
  let R := periodicRotation L θ
  let S := periodicReflection L
  have hg : Integrable g μ := (L2.integrable_inner (𝕜 := ℝ) r.val u).congr
    (hr.mono fun p hp ↦ congrArg (fun v : Cartesian ↦ ⟪v, u p⟫_ℝ) hp)
  have hR : MeasurePreserving R μ μ := measurePreserving_periodicRotation_tube hc θ
  have hS : MeasurePreserving S μ μ := measurePreserving_periodicReflection_tube hc
  have hgR := hR.integrable_comp_of_integrable hg
  have hgS := hS.integrable_comp_of_integrable hg
  have hgRS := (hR.comp hS).integrable_comp_of_integrable hg
  have huR : (fun p ↦ u (R p)) =ᵐ[μ] fun p ↦ rotation θ (u p) := hw.1 θ
  have huS : (fun p ↦ u (S p)) =ᵐ[μ] fun p ↦ reflection (u p) := hw.2
  have hSum : (fun p ↦ g p + g (R p) + g (S p) + g (R (S p))) =ᵐ[μ]
      fun p ↦ 4 * (b 2 * u p 2) := by
    filter_upwards [huR, huS, hS.quasiMeasurePreserving.ae_eq_comp huR] with p hpR hpS hpRS
    change u (R (S p)) = rotation θ (u (S p)) at hpRS
    dsimp only [g]
    rw [hpR, hpS, hpRS, hpS]
    exact rigidRepresentative_pairing_sum a b (u p) p
  have hI := integral_congr_ae hSum
  have h1 := integral_add ((hg.add hgR).add hgS) hgRS
  have h2 := integral_add (hg.add hgR) hgS
  have h3 := integral_add hg hgR
  change (∫ a, (g + g ∘ R + g ∘ S) a + (g ∘ R ∘ S) a ∂μ) = _ at hI
  rw [h1, show (∫ a, (g + g ∘ R + g ∘ S) a ∂μ) = (∫ a, (g + g ∘ R) a + (g ∘ S) a ∂μ) from rfl,
    h2, show (∫ a, (g + g ∘ R) a ∂μ) = (∫ a, g a + (g ∘ R) a ∂μ) from rfl, h3] at hI
  have hIR : (∫ a, (g ∘ R) a ∂μ) = ∫ a, g a ∂μ := integral_precomp_measurePreserving hR hg
  have hIS : (∫ a, (g ∘ S) a ∂μ) = ∫ a, g a ∂μ := integral_precomp_measurePreserving hS hg
  have hIRS : (∫ a, (g ∘ R ∘ S) a ∂μ) = ∫ a, g a ∂μ :=
    integral_precomp_measurePreserving (hR.comp hS) hg
  rw [hIR, hIS, hIRS, integral_const_mul, integral_const_mul] at hI
  have hPair : ⟪r.val, u⟫_ℝ = ∫ p, g p ∂μ := by
    rw [L2.inner_def]
    exact integral_congr_ae
      (hr.mono fun p hp ↦ congrArg (fun v : Cartesian ↦ ⟪v, u p⟫_ℝ) hp)
  rw [hPair, periodicAxialIntegral_apply]
  change (∫ p, g p ∂μ) = b 2 * (∫ p, u p 2 ∂μ)
  linarith only [hI]

/-- An equivariant periodic velocity of zero axial integral belongs to the
rigid-orthogonal subspace in the periodic Korn inequality. -/
theorem mem_periodicRigidOrthogonal_of_equivariant (hc : Continuous h) (w : periodicH1Graph hc)
    (hw : VelocityEquivariantAE h (w : PeriodicSobolevJet h).fst)
    (hM : periodicAxialIntegral hc w = 0) : w ∈ periodicRigidOrthogonal hc := by
  apply (mem_periodicRigidOrthogonal_iff hc w).2
  intro r
  obtain ⟨c, hcPair⟩ := inner_periodicRigid_eq_axialIntegral hc w hw r
  rw [hcPair, hM, mul_zero]

private theorem periodicStrainProjection_eq_strain (hc : Continuous h) (w : periodicH1Graph hc) :
    periodicStrainProjection hc w = periodicStrain hc w :=
  Lp.ext ((periodicStrainProjection_ae hc w).trans (periodicStrain_coeFn hc w).symm)

set_option maxHeartbeats 1000000 in
/-- The periodic Korn estimate gives coercivity on precisely the
zero-axial equivariant solver domain. -/
theorem periodicKorn_of_cut_compact {hc : Continuous h} (A : OrthogonalAveraging hc)
    (hp : ∀ z, 0 < h z) (h₂ : ContDiff ℝ 2 (liftCircle L h))
    (hCut : IsCompactOperator (velocityProjection (cutTube h))) : PeriodicKorn A.toPeriodicAveraging := by
  obtain ⟨C, hC, hK⟩ := exists_periodic_orthogonalKorn_of_cut_compact hc hp h₂ hCut
  refine ⟨C, hC, fun w hM ↦ ?_⟩
  have hw := fixedVelocity_equivariant A w
  have hBound := hK w (mem_periodicRigidOrthogonal_of_equivariant hc w hw hM)
  change ‖(w : periodicH1Graph hc)‖ ≤ C * ‖periodicStrain hc (w : periodicH1Graph hc)‖
  simpa only [periodicStrainProjection_eq_strain] using hBound

/-- Korn's estimate on the actual equivariant periodic solver domain. -/
theorem periodicKorn_of_orthogonalAveraging {hc : Continuous h} (A : OrthogonalAveraging hc)
    (hp : ∀ z, 0 < h z) (h₂ : ContDiff ℝ 2 (liftCircle L h)) :
    PeriodicKorn A.toPeriodicAveraging :=
  periodicKorn_of_cut_compact A hp h₂ (isCompactOperator_cutTube_velocityProjection Fact.out hc hp h₂)

end

end DropFormation.Manuscript.S07.Lemma02PeriodicEquivariantKorn
