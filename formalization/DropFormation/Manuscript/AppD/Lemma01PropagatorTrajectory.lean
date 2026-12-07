import DropFormation.Manuscript.AppD.Lemma01PropagatorInterval
import DropFormation.Manuscript.AppD.Lemma01PropagatorOperator
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The measurable cylinder trajectory in Lemma D.1

The symbol and its inverse Fourier kernel can be chosen jointly measurably
in the upper endpoint and the frequency or spatial variable. At zero time
mass the physical-space representative is the initial data.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Convolution FourierTransform RealInnerProductSpace

namespace DropFormation.Manuscript.AppD.Lemma01

open DropFormation.Manuscript.AppD.Lemma01Convolution
open DropFormation.Manuscript.AppD.Lemma01FrequencyBounds
open DropFormation.Manuscript.AppD.Lemma01PropagatorPhase

noncomputable section

/-- The cylinder evolution from the initial time, extended by the initial
data outside the time interval. -/
def cylinderPropagatorTrajectory {a r θ : ℝ → ℝ} {s t R : ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (f₀ : LInf) (u : ℝ) : LInf :=
  if hu : u ∈ Icc s t then cylinderPropagator (h.restrict_interval le_rfl hu.2) f₀ else f₀

theorem cylinderPropagatorTrajectory_of_mem {a r θ : ℝ → ℝ} {s t R : ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (f₀ : LInf) {u : ℝ}
    (hu : u ∈ Icc s t) :
    cylinderPropagatorTrajectory h f₀ u =
      cylinderPropagator (h.restrict_interval (u := s) (v := u) le_rfl hu.2) f₀ := by
  rw [cylinderPropagatorTrajectory, dite_eq_left hu]

private theorem measurable_cylinderPrimitive {ν : Measure ℝ} [SFinite ν]
    {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (fun p : ℝ × ℝ => ∫ v, (Iic p.1).indicator (fun w => g (p.2, w)) v ∂ν) := by
  let D : Set ((ℝ × ℝ) × ℝ) := {q | q.2 ≤ q.1.1}
  let G : (ℝ × ℝ) × ℝ → ℝ := fun q => g (q.1.2, q.2)
  have hD : MeasurableSet D := measurableSet_le measurable_snd (measurable_fst.comp measurable_fst)
  have hG : Measurable G := hg.comp
    ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hm : Measurable (fun p : ℝ × ℝ => ∫ v, D.indicator G (p, v) ∂ν) :=
    ((hG.indicator hD).stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  convert hm using 1
  funext p
  apply integral_congr_ae
  exact Eventually.of_forall fun v => by
    by_cases hv : v ≤ p.1 <;> simp [D, G, hv]

private theorem restrict_Ioc_initial {s u t : ℝ} (hut : u ≤ t) :
    ((volume : Measure ℝ).restrict (Ioc s t)).restrict (Iic u) =
      volume.restrict (Ioc s u) := by
  rw [Measure.restrict_restrict measurableSet_Iic]
  congr 1
  ext v
  exact ⟨fun hv => ⟨hv.2.1, hv.1⟩, fun hv => ⟨hv.2, ⟨hv.1, hv.2.trans hut⟩⟩⟩

private def localizedCylinderPhase (ν : Measure ℝ) (a r θ : ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ :=
  ∫ v, (Iic p.1).indicator
    (fun w => a w * extendedCylinderPsi (θ w) (r w * p.2)) v ∂ν

set_option maxHeartbeats 600000 in
private theorem measurable_cylinderIntegrand
    {a r θ : ℝ → ℝ} (ha : Measurable a) (hr : Measurable r) (hθ : Measurable θ) :
    Measurable (fun p : ℝ × ℝ => a p.2 * extendedCylinderPsi (θ p.2) (r p.2 * p.1)) := by
  have hweight : Measurable (fun p : ℝ × ℝ => a p.2) := ha.comp measurable_snd
  have hangle : Measurable (fun p : ℝ × ℝ => θ p.2) := hθ.comp measurable_snd
  have hscaled : Measurable (fun p : ℝ × ℝ => r p.2 * p.1) :=
    (hr.comp measurable_snd).mul measurable_fst
  exact hweight.mul (continuous_extendedCylinderPsi.measurable2 hangle hscaled)

private theorem measurable_localizedCylinderPhase {ν : Measure ℝ} [SFinite ν]
    {a r θ : ℝ → ℝ} (ha : Measurable a) (hr : Measurable r) (hθ : Measurable θ) :
    Measurable (localizedCylinderPhase ν a r θ) := by
  unfold localizedCylinderPhase
  exact measurable_cylinderPrimitive (measurable_cylinderIntegrand ha hr hθ)

private theorem localizedCylinderPhase_eq_integrated {s u t k : ℝ} {a r θ a₀ r₀ θ₀ : ℝ → ℝ}
    (hut : u ≤ t)
    (ha : a =ᵐ[volume.restrict (Ioc s t)] a₀)
    (hr : r =ᵐ[volume.restrict (Ioc s t)] r₀)
    (hθ : θ =ᵐ[volume.restrict (Ioc s t)] θ₀) :
    localizedCylinderPhase (volume.restrict (Ioc s t)) a₀ r₀ θ₀ (u, k) =
      integratedCylinderPhase (volume.restrict (Ioc s u)) a r θ k := by
  have hsub : Ioc s u ⊆ Ioc s t := Ioc_subset_Ioc le_rfl hut
  unfold localizedCylinderPhase integratedCylinderPhase
  rw [integral_indicator measurableSet_Iic, restrict_Ioc_initial hut]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub ha,
    ae_restrict_of_ae_restrict_of_subset hsub hr,
    ae_restrict_of_ae_restrict_of_subset hsub hθ] with v hav hrv hθv
  rw [← hav, ← hrv, ← hθv]

private def localizedCylinderMass (ν : Measure ℝ) (a : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ v, (Iic u).indicator a v ∂ν

private theorem measurable_localizedCylinderMass {ν : Measure ℝ} [SFinite ν]
    {a : ℝ → ℝ} (ha : Measurable a) : Measurable (localizedCylinderMass ν a) :=
  (measurable_cylinderPrimitive (ν := ν) (g := fun p => a p.2) (ha.comp measurable_snd)).comp
    (measurable_id.prodMk (measurable_const (a := (0 : ℝ))))

private theorem localizedCylinderMass_eq_integral {s u t : ℝ} {a a₀ : ℝ → ℝ}
    (hut : u ≤ t) (ha : a =ᵐ[volume.restrict (Ioc s t)] a₀) :
    localizedCylinderMass (volume.restrict (Ioc s t)) a₀ u =
      ∫ v, a v ∂(volume.restrict (Ioc s u)) := by
  unfold localizedCylinderMass
  rw [integral_indicator measurableSet_Iic, restrict_Ioc_initial hut]
  have hau : a =ᵐ[volume.restrict (Ioc s u)] a₀ :=
    ae_restrict_of_ae_restrict_of_subset (Ioc_subset_Ioc le_rfl hut) ha
  exact integral_congr_ae hau.symm

private theorem exists_measurable_cylinderMultiplier_and_mass {a r θ : ℝ → ℝ} {s t R : ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) :
    ∃ (m : ℝ × ℝ → ℂ) (mass : ℝ → ℝ), Measurable m ∧ Measurable mass ∧
      ∀ u ∈ Icc s t, mass u = (∫ v, a v ∂(volume.restrict (Ioc s u))) ∧
        ∀ k : ℝ, m (u, k) = evolutionMultiplier (volume.restrict (Ioc s u)) a r θ k := by
  let ν : Measure ℝ := volume.restrict (Ioc s t)
  have ha : AEMeasurable a ν := h.weight_integrable.aemeasurable
  have hr : AEMeasurable r ν := h.radius_measurable
  have hθ : AEMeasurable θ ν := h.tension_measurable
  let a₀ : ℝ → ℝ := ha.mk a
  let r₀ : ℝ → ℝ := hr.mk r
  let θ₀ : ℝ → ℝ := hθ.mk θ
  let m : ℝ × ℝ → ℂ := fun p => (Real.exp (-localizedCylinderPhase ν a₀ r₀ θ₀ p) : ℂ)
  let mass := localizedCylinderMass ν a₀
  have hP : Measurable (localizedCylinderPhase ν a₀ r₀ θ₀) :=
    measurable_localizedCylinderPhase ha.measurable_mk hr.measurable_mk hθ.measurable_mk
  have hm : Measurable m := Complex.continuous_ofReal.measurable.comp
    (Real.continuous_exp.measurable.comp hP.neg)
  have hmass : Measurable mass := measurable_localizedCylinderMass ha.measurable_mk
  refine ⟨m, mass, hm, hmass, fun u hu => ⟨?_, ?_⟩⟩
  · exact localizedCylinderMass_eq_integral hu.2 ha.ae_eq_mk
  · intro k
    have hphase : localizedCylinderPhase ν a₀ r₀ θ₀ (u, k) =
        integratedCylinderPhase (volume.restrict (Ioc s u)) a r θ k :=
      localizedCylinderPhase_eq_integrated hu.2 ha.ae_eq_mk hr.ae_eq_mk hθ.ae_eq_mk
    exact congrArg (fun x : ℝ => (Real.exp (-x) : ℂ)) hphase

private theorem measurable_uncurry_fourierInv {T : Type*} [MeasurableSpace T]
    {m : T × ℝ → ℂ} (hm : Measurable m) :
    Measurable (fun p : T × ℝ => (𝓕⁻ (fun k : ℝ => m (p.1,k))) p.2) := by
  simp_rw [Real.fourierInv_eq', smul_eq_mul]
  have hphase : Continuous
      (fun q : ℝ × ℝ => Complex.exp ((↑(2 * Real.pi * ⟪q.1, q.2⟫) : ℂ) * Complex.I)) := by
    fun_prop
  have hphaseJoint : Measurable
      (fun q : (T × ℝ) × ℝ =>
        Complex.exp ((↑(2 * Real.pi * ⟪q.2, q.1.2⟫) : ℂ) * Complex.I)) :=
    hphase.measurable.comp (measurable_snd.prodMk measurable_fst.snd)
  have hmJoint : Measurable (fun q : (T × ℝ) × ℝ => m (q.1.1, q.2)) :=
    hm.comp (measurable_fst.fst.prodMk measurable_snd)
  exact (hphaseJoint.mul hmJoint).stronglyMeasurable.integral_prod_right'.measurable

private theorem measurable_uncurry_convolve {T : Type*} [MeasurableSpace T]
    {K : T × ℝ → ℂ} {f : ℝ → ℂ} (hK : Measurable K) (hf : Measurable f) :
    Measurable (fun p : T × ℝ => convolve (fun y => K (p.1,y)) f p.2) := by
  change Measurable (fun p : T × ℝ => ∫ y : ℝ, K (p.1,y) * f (p.2-y))
  have hkernel : Measurable (fun q : (T × ℝ) × ℝ => K (q.1.1, q.2)) :=
    hK.comp (measurable_fst.fst.prodMk measurable_snd)
  have hshift : Measurable (fun q : (T × ℝ) × ℝ => f (q.1.2-q.2)) :=
    hf.comp (measurable_fst.snd.sub measurable_snd)
  exact (hkernel.mul hshift).stronglyMeasurable.integral_prod_right'.measurable

/-- A jointly measurable representative whose sections realize the frozen-cylinder
evolution for almost every time in the interval. -/
theorem exists_spacetime_cylinderPropagatorTrajectory {a r θ : ℝ → ℝ} {s t R : ℝ}
    (h : PhaseCoefficients (volume.restrict (Ioc s t)) a r θ R) (f₀ : LInf) :
    ∃ F : ℝ × ℝ → ℂ,
      AEStronglyMeasurable F ((volume.restrict (Ioc s t)).prod volume) ∧
        ∀ᵐ u ∂(volume.restrict (Ioc s t)),
          (fun x => F (u, x)) =ᵐ[volume] ⇑(cylinderPropagatorTrajectory h f₀ u) := by
  classical
  obtain ⟨m, mass, hm, hmass, hdata⟩ := exists_measurable_cylinderMultiplier_and_mass h
  have hf₀ : AEMeasurable (⇑f₀) volume := (Lp.memLp f₀).aestronglyMeasurable.aemeasurable
  let f : ℝ → ℂ := hf₀.mk (⇑f₀)
  have hf : Measurable f := hf₀.measurable_mk
  have hfeq : f =ᵐ[volume] (⇑f₀) := hf₀.ae_eq_mk.symm
  let K : ℝ × ℝ → ℂ := fun p => (𝓕⁻ (fun k : ℝ => m (p.1, k))) p.2
  have hK : Measurable K := measurable_uncurry_fourierInv hm
  let C : ℝ × ℝ → ℂ := fun p => convolve (fun y : ℝ => K (p.1, y)) f p.2
  have hC : Measurable C := measurable_uncurry_convolve hK hf
  let Z : Set (ℝ × ℝ) := {p | mass p.1 = 0}
  have hZ : MeasurableSet Z := measurableSet_eq_fun (hmass.comp measurable_fst) measurable_const
  let F : ℝ × ℝ → ℂ := Z.piecewise (fun p => f p.2) C
  have hF : Measurable F := Measurable.piecewise hZ (hf.comp measurable_snd) hC
  refine ⟨F, hF.aestronglyMeasurable, ?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
  have huC : u ∈ Icc s t := Ioc_subset_Icc_self hu
  obtain ⟨hmass_u, hm_u⟩ := hdata u huC
  let hc := h.restrict_interval (u := s) (v := u) le_rfl hu.2
  rw [cylinderPropagatorTrajectory_of_mem h f₀ huC]
  by_cases hz : mass u = 0
  · rw [cylinderPropagator_of_mass_zero hc (hmass_u.symm.trans hz),
      ContinuousLinearMap.id_apply]
    filter_upwards [hfeq] with x hx
    have hxZ : (u, x) ∈ Z := hz
    change Z.piecewise (fun p => f p.2) C (u, x) = _
    rw [piecewise_eq_of_mem Z (fun p => f p.2) C hxZ]
    exact hx
  · have hn : (∫ v, a v ∂(volume.restrict (Ioc s u))) ≠ 0 :=
      fun hw => hz (hmass_u.trans hw)
    have hp : 0 < ∫ v, a v ∂(volume.restrict (Ioc s u)) :=
      (integral_nonneg_of_ae hc.weight_nonneg).lt_of_ne hn.symm
    rw [cylinderPropagator_of_mass_pos hc hp]
    let kernel := 𝓕⁻ (evolutionMultiplier (volume.restrict (Ioc s u)) a r θ)
    have hku : (fun y : ℝ => K (u, y)) = kernel := by
      change (𝓕⁻ (fun k : ℝ => m (u, k))) = _
      rw [funext hm_u]
    have hi : Integrable kernel volume := evolutionInverseKernel_integrable hc hp
    have hconv : convolve kernel f = convolve kernel (⇑f₀) :=
      convolution_congr (ContinuousLinearMap.mul ℂ ℂ) EventuallyEq.rfl hfeq
    filter_upwards [coeFn_convolveToLp kernel hi f₀] with x hx
    change (F (u, x) : ℂ) = convolveToLp kernel hi f₀ x
    rw [hx]
    have hxZ : (u, x) ∉ Z := hz
    change Z.piecewise (fun p => f p.2) C (u, x) = _
    rw [piecewise_eq_of_notMem Z (fun p => f p.2) C hxZ]
    change convolve (fun y : ℝ => K (u, y)) f x = _
    rw [hku, hconv]

end

end DropFormation.Manuscript.AppD.Lemma01
