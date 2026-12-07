import DropFormation.Manuscript.AppC.Lemma02DecayFromSlabs
import DropFormation.Manuscript.AppC.Lemma02WeakTest

/-!
# Tube decay from the weak traction law and the local slab estimates

The radius-sized local slabs are the domains of the Korn and pressure
estimates. The ramp test and the subsequent iteration are derived here.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace DropFormation.Manuscript.AppC.Lemma02TubeDecay

open AppA.Lemma03LocalMollify Lemma02RampCancellation Lemma02EnergyGeometry
open Lemma02DecayFromSlabs Lemma02Iteration Lemma02Stress Lemma02WeakTest
open S02.Prop01Balance (sectionPoint)

/-- The homogeneous traction pairing on tests supported away from the end planes. -/
def EndSupportedWeakTraction (Ω : Set Cartesian) (a b : ℝ)
    (p : Cartesian → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian) : Prop :=
  ∀ (φ : Cartesian → Cartesian) (B : Cartesian → Cartesian →L[ℝ] Cartesian),
    WeakDerivative volume Ω φ B → MemLp φ 2 (volume.restrict Ω) → MemLp B 2 (volume.restrict Ω) →
    (∃ K : Set ℝ, IsCompact K ∧ K ⊆ Ioo a b ∧ ∀ x, x 2 ∉ K → φ x = 0 ∧ B x = 0) →
    (∫ x in Ω, frobeniusPairing (stress 1 (p x) (A x)) (B x)) = 0

/-- Local translated velocity and pressure bounds on the physical radius slabs. -/
def HasRadiusSlabEstimates (h : ℝ → ℝ) (Ω : Set Cartesian) (w : Cartesian → Cartesian)
    (p : Cartesian → ℝ) (A : Cartesian → Cartesian →L[ℝ] Cartesian) (K : ℝ) : Prop :=
  ∀ c : ℝ, radiusSlab h c ⊆ Ω → ∃ m : ℝ,
    IntegrableOn (fun x => ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) (radiusSlab h c) ∧
      (∫ x in radiusSlab h c, p x ^ 2) ≤ K * (∫ x in radiusSlab h c, strainDensity (A x)) ∧
      (∫ x in radiusSlab h c, ‖w x - m • EuclideanSpace.single 2 1‖ ^ 2) ≤
        K * (∫ x in radiusSlab h c, strainDensity (A x))

/-- The decay factor shared by all tubes with the same local slab constant. -/
noncomputable def tubeDecayFactor (K : ℝ) : ℝ := rampDecayFactor (4 + K + K / 2)

theorem tubeDecayFactor_mem_Ioo {K : ℝ} (hK : 0 ≤ K) : tubeDecayFactor K ∈ Ioo (0 : ℝ) 1 := by
  have hC : 0 < 4 + K + K / 2 := by linarith only [hK]
  exact rampDecayFactor_mem_Ioo hC

theorem strain_decay_of_weak_traction_and_radiusSlabs {h : ℝ → ℝ} (hh : Measurable h)
    {a b K : ℝ} (hK : 0 ≤ K)
    (hRadius : ∀ z ∈ Icc a b, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ (11 / 10 : ℝ))
    {w : Cartesian → Cartesian} {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hDeriv : WeakDerivative volume (rampSlab h (Icc a b)) w A)
    (hw : MemLp w 2 (volume.restrict (rampSlab h (Icc a b))))
    (hA : MemLp A 2 (volume.restrict (rampSlab h (Icc a b))))
    (hDiv : ∀ᵐ x ∂(volume.restrict (rampSlab h (Icc a b))), divergenceOf (A x) = 0)
    (hf : IntegrableOn (fun x => strainDensity (A x)) (rampSlab h (Icc a b)))
    (hp : IntegrableOn (fun x => p x ^ 2) (rampSlab h (Icc a b)))
    (hPair : IntegrableOn (fun x => ⟪stressColumn p A x, w x⟫_ℝ) (rampSlab h (Icc a b)))
    (hColumn : IntegrableOn (fun x => stressColumn p A x 2) (rampSlab h (Icc a b)))
    (hForce : ∀ᵐ z ∂(volume.restrict (Icc a b)),
      (∫ y in Metric.ball (0 : Transverse) (h z), stressColumn p A (sectionPoint y z) 2) = 0)
    (hWeak : EndSupportedWeakTraction (rampSlab h (Icc a b)) a b p A)
    (hLocal : HasRadiusSlabEstimates h (rampSlab h (Icc a b)) w p A K) :
    ∀ d, 1 ≤ d → d ≤ (b - a) / 2 →
      energy h (fun x => strainDensity (A x)) a b d ≤
        tubeDecayFactor K ^ ⌊(d - 1) / 3⌋ * energy h (fun x => strainDensity (A x)) a b 0 := by
  let C := 4 + K + K / 2
  have hC : 0 < C := by dsimp only [C]; linarith only [hK]
  have hUnit (u : ℝ) (ha : a ≤ u - 1) (hb : u + 2 ≤ b) : ∃ m : ℝ,
      |∫ x in rampSlab h (Ioo u (u + 1)),
        ⟪stressColumn p A x, w x - m • EuclideanSpace.single 2 1⟫_ℝ| ≤
      C * ∫ x in rampSlab h (Ioo (u - 1) (u + 2)), strainDensity (A x) := by
    let c := u + 1 / 2
    have hc : c ∈ Icc a b := ⟨by dsimp only [c]; linarith only [ha], by dsimp only [c]; linarith only [hb]⟩
    have hcLower : (1 / 2 : ℝ) ≤ h c := (by norm_num : (1 / 2 : ℝ) ≤ 9 / 10).trans (hRadius c hc).1
    have hcUpper : h c ≤ 3 / 2 := (hRadius c hc).2.trans (by norm_num)
    have hWideSub : rampSlab h (Ioo (u - 1) (u + 2)) ⊆ rampSlab h (Icc a b) :=
      rampSlab_mono h (fun _ hz => ⟨ha.trans hz.1.le, hz.2.le.trans hb⟩)
    have hLocalSub : radiusSlab h c ⊆ rampSlab h (Icc a b) :=
      (radiusSlab_subset_enlargedRamp hcUpper).trans hWideSub
    have hRampSub : rampSlab h (Ioo u (u + 1)) ⊆ rampSlab h (Icc a b) :=
      (ramp_subset_radiusSlab hcLower).trans hLocalSub
    obtain ⟨m, hmInt, hpBound, hmBound⟩ := hLocal c hLocalSub
    refine ⟨m, abs_unit_ramp_pairing_le_of_radiusSlab_estimates hh hcLower hcUpper hK hK ?_
      (hf.mono_set hWideSub) (hp.mono_set hLocalSub) hmInt hpBound hmBound⟩
    refine ((hPair.mono_set hRampSub).sub ((hColumn.mono_set hRampSub).const_mul m)).congr ?_
    exact Eventually.of_forall fun x => by
      change ⟪stressColumn p A x, w x⟫_ℝ - m * stressColumn p A x 2 =
        ⟪stressColumn p A x, w x - m • EuclideanSpace.single 2 1⟫_ℝ
      rw [inner_sub_right, real_inner_smul_right, EuclideanSpace.inner_single_right]
      simp
  refine tube_decay_of_enlarged_ramp_bounds hh hC hf hPair hColumn hForce ?_ ?_
  · intro χ hχ hSupp
    exact stress_identity_of_smooth_axial_cutoff hDeriv hw hA hDiv hf hPair hWeak hχ hSupp
  · intro r hr hGap
    obtain ⟨mL, hL⟩ := hUnit (a + r) (by linarith only [hr]) (by linarith only [hGap, hr])
    obtain ⟨mR, hR⟩ := hUnit (b - r - 1) (by linarith only [hGap, hr]) (by linarith only [hr])
    refine ⟨mL, mR, hL, ?_⟩
    simpa only [sub_add_cancel, show b - r - 1 - 1 = b - r - 2 by ring,
      show b - r - 1 + 2 = b - r + 1 by ring] using hR

end DropFormation.Manuscript.AppC.Lemma02TubeDecay
