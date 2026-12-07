import DropFormation.Manuscript.AppA.Lemma01PiolaCommute
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
import DropFormation.Manuscript.AppC.Lemma02Stress

/-!
# Extension of the local pressure test to zero trace

On the completed Sobolev graph the stress and body force act by the
Frobenius and Cartesian `L²` inner products. Their equality on compactly
supported tests extends by density. The restricted gradient retains the
divergence and the squared graph norm controls the volume energy.
-/

namespace DropFormation.Manuscript.AppB.Lemma01PressureClosure

open Filter InnerProductSpace MeasureTheory Set
open AppA.Lemma01JetIdentity AppA.Lemma01PiolaCommute AppA.Lemma01PiolaGraph
open AppA.Lemma01ZeroTraceGraph AppA.Lemma03PhysicalGradient AppC.Lemma02Stress
open scoped InnerProductSpace

noncomputable section

/-- The volume velocity of a global Sobolev jet restricted to the slab. -/
def pressureTestVelocity (U : Set Cartesian) :
    SobolevJet →L[ℝ] Lp Cartesian 2 (volume.restrict U) :=
  (LpToLpRestrictCLM Cartesian Cartesian ℝ volume 2 U).comp (WithLp.fstL 2 ℝ _ _)

private def pressureTestEntries (U : Set Cartesian) :
    SobolevJet →L[ℝ] Lp FrobeniusGradient 2 (volume.restrict U) :=
  (LpToLpRestrictCLM Cartesian FrobeniusGradient ℝ volume 2 U).comp (WithLp.sndL 2 ℝ _ _)

/-- The physical operator gradient of the slab test. -/
def pressureTestGradient (U : Set Cartesian) :
    SobolevJet →L[ℝ] Lp (Cartesian →L[ℝ] Cartesian) 2 (volume.restrict U) :=
  (cartesianFrobenius.symm.toContinuousLinearMap.compLpL 2 (volume.restrict U)).comp
    (pressureTestEntries U)

theorem pressureTestVelocity_coeFn (U : Set Cartesian) (w : SobolevJet) :
    ⇑(pressureTestVelocity U w) =ᵐ[volume.restrict U] ⇑w.fst :=
  LpToLpRestrictCLM_coeFn ℝ U w.fst

private theorem pressureTestEntries_coeFn (U : Set Cartesian) (w : SobolevJet) :
    ⇑(pressureTestEntries U w) =ᵐ[volume.restrict U] ⇑w.snd :=
  LpToLpRestrictCLM_coeFn ℝ U w.snd

private theorem pressureTestGradient_coeFn (U : Set Cartesian) (w : SobolevJet) :
    ⇑(pressureTestGradient U w) =ᵐ[volume.restrict U]
      fun x => cartesianFrobenius.symm (pressureTestEntries U w x) :=
  cartesianFrobenius.symm.toContinuousLinearMap.coeFn_compLpL (p := 2) (pressureTestEntries U w)

private theorem frobeniusInner_eq_pairing (A B : Cartesian →L[ℝ] Cartesian) :
    ⟪cartesianFrobenius A, cartesianFrobenius B⟫_ℝ = frobeniusPairing A B := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, cartesianFrobenius_apply, frobeniusPairing]
  exact Finset.sum_comm

private theorem frobenius_fderiv (w : Cartesian → Cartesian) (x : Cartesian) :
    cartesianFrobenius.symm (gradientEntries w x) = fderiv ℝ w x := by
  rw [← cartesianFrobenius_fderiv, ContinuousLinearEquiv.symm_apply_apply]

private theorem stressIntegral_eq_inner (U : Set Cartesian)
    {S : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hS : MemLp (cartesianFrobenius ∘ S) 2 (volume.restrict U)) (w : SobolevJet) :
    ⟪hS.toLp (cartesianFrobenius ∘ S), pressureTestEntries U w⟫_ℝ =
      ∫ x in U, frobeniusPairing (S x) (pressureTestGradient U w x) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hS.coeFn_toLp, pressureTestGradient_coeFn U w] with x hSx hGx
  change hS.toLp (cartesianFrobenius ∘ S) x = cartesianFrobenius (S x) at hSx
  rw [hSx, hGx, ← frobeniusInner_eq_pairing, ContinuousLinearEquiv.apply_symm_apply]

private theorem forceIntegral_eq_inner (U : Set Cartesian) {F : Cartesian → Cartesian}
    (hF : MemLp F 2 (volume.restrict U)) (w : SobolevJet) :
    ⟪hF.toLp F, pressureTestVelocity U w⟫_ℝ =
      ∫ x in U, ⟪F x, pressureTestVelocity U w x⟫_ℝ := by
  rw [L2.inner_def]
  exact integral_congr_ae (hF.coeFn_toLp.mono fun x hx =>
    congrArg (fun v : Cartesian => ⟪v, pressureTestVelocity U w x⟫_ℝ) hx)

/-- The stress and volume force identity holds for every zero-trace jet. -/
theorem stress_force_identity_zeroTraceGraph {U : Set Cartesian}
    {S : Cartesian → Cartesian →L[ℝ] Cartesian} {F : Cartesian → Cartesian}
    (hS : MemLp S 2 (volume.restrict U)) (hF : MemLp F 2 (volume.restrict U))
    (hTests : ∀ u : Cartesian → Cartesian, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
      (∫ x in U, frobeniusPairing (S x) (fderiv ℝ u x)) = ∫ x in U, ⟪F x, u x⟫_ℝ)
    (w : zeroTraceGraph U) :
    (∫ x in U, frobeniusPairing (S x) (pressureTestGradient U w x)) =
      ∫ x in U, ⟪F x, pressureTestVelocity U w x⟫_ℝ := by
  have hSF : MemLp (cartesianFrobenius ∘ S) 2 (volume.restrict U) :=
    memLp_cartesianFrobenius_iff.mpr hS
  let L (v : zeroTraceGraph U) : ℝ :=
    ⟪hSF.toLp (cartesianFrobenius ∘ S), pressureTestEntries U v⟫_ℝ
  let R (v : zeroTraceGraph U) : ℝ := ⟪hF.toLp F, pressureTestVelocity U v⟫_ℝ
  have hL : Continuous L := continuous_const.inner ((pressureTestEntries U).continuous.comp continuous_subtype_val)
  have hR : Continuous R := continuous_const.inner ((pressureTestVelocity U).continuous.comp continuous_subtype_val)
  have hEq : L w = R w := by
    refine (testEmbedding_dense U).induction_on w (isClosed_eq hL hR) ?_
    intro u
    let v : Cartesian → Cartesian := u
    let hu : ContDiff ℝ 1 v := u.property.1
    let huK : HasCompactSupport v := u.property.2.1
    have hVel : ⇑(pressureTestVelocity U (testJet v hu huK)) =ᵐ[volume.restrict U] v :=
      (pressureTestVelocity_coeFn U _).trans (ae_restrict_of_ae (memLp_testField hu huK).coeFn_toLp)
    have hEntries : ⇑(pressureTestEntries U (testJet v hu huK)) =ᵐ[volume.restrict U] gradientEntries v :=
      (pressureTestEntries_coeFn U _).trans
        (ae_restrict_of_ae (memLp_testGradient hu huK).coeFn_toLp)
    have hGrad : ⇑(pressureTestGradient U (testJet v hu huK)) =ᵐ[volume.restrict U] fderiv ℝ v := by
      filter_upwards [pressureTestGradient_coeFn U (testJet v hu huK), hEntries] with x hx hg
      rw [hx, hg, frobenius_fderiv]
    rw [testEmbedding_apply]
    change ⟪hSF.toLp (cartesianFrobenius ∘ S), pressureTestEntries U (testJet v hu huK)⟫_ℝ =
      ⟪hF.toLp F, pressureTestVelocity U (testJet v hu huK)⟫_ℝ
    rw [stressIntegral_eq_inner U hSF, forceIntegral_eq_inner U hF]
    calc
      _ = ∫ x in U, frobeniusPairing (S x) (fderiv ℝ v x) := by
        apply integral_congr_ae
        filter_upwards [hGrad] with x hx
        rw [hx]
      _ = ∫ x in U, ⟪F x, v x⟫_ℝ := hTests v hu huK u.property.2.2
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hVel] with x hx
        rw [hx]
  exact (stressIntegral_eq_inner U hSF w).symm.trans (hEq.trans (forceIntegral_eq_inner U hF w))

set_option maxHeartbeats 1700000 in
/-- The stress and the added flux are square integrable when pressure and strain are. -/
theorem memLp_stress_add_of_strain {μ : Measure Cartesian}
    {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hp : MemLp p 2 μ) (hA : MemLp (fun x => strain (A x)) 2 μ) (hΦ : MemLp Φ 2 μ) :
    MemLp (fun x => stress 1 (p x) (A x) + Φ x) 2 μ := by
  let I : Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.id ℝ Cartesian
  have hpI : MemLp (fun x => p x • I) 2 μ :=
    (ContinuousLinearMap.toSpanSingleton ℝ I).comp_memLp' hp
  have hS : MemLp (fun x => (2 : ℝ) • strain (A x)) 2 μ := hA.const_smul (2 : ℝ)
  have hPoint (x : Cartesian) : (2 : ℝ) • strain (A x) - p x • I = stress 1 (p x) (A x) := by
    rw [stress, mul_one, sub_eq_add_neg, add_comm]
    exact congrArg (fun D : Cartesian →L[ℝ] Cartesian => D + (2 : ℝ) • strain (A x))
      (neg_smul (p x) I).symm
  have hData : MemLp (fun x => (2 : ℝ) • strain (A x) - p x • I + Φ x) 2 μ :=
    (hS.sub hpI).add hΦ
  exact hData.ae_eq (Eventually.of_forall fun x => congrArg (fun D => D + Φ x) (hPoint x))

set_option maxHeartbeats 800000 in
/-- The pressure test with the additional stress holds on the zero-trace lift. -/
theorem pressure_test_identity_zeroTraceGraph {U : Set Cartesian}
    {p : Cartesian → ℝ} {A Φ : Cartesian → Cartesian →L[ℝ] Cartesian} {F : Cartesian → Cartesian}
    (hp : MemLp p 2 (volume.restrict U)) (hA : MemLp (fun x => strain (A x)) 2 (volume.restrict U))
    (hΦ : MemLp Φ 2 (volume.restrict U)) (hF : MemLp F 2 (volume.restrict U))
    (hTests : ∀ u : Cartesian → Cartesian, ContDiff ℝ 1 u → HasCompactSupport u → tsupport u ⊆ U →
      (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (fderiv ℝ u x)) =
        ∫ x in U, ⟪F x, u x⟫_ℝ)
    (w : zeroTraceGraph U) :
    (∫ x in U, frobeniusPairing (stress 1 (p x) (A x) + Φ x) (pressureTestGradient U w x)) =
      ∫ x in U, ⟪F x, pressureTestVelocity U w x⟫_ℝ := by
  have hS := memLp_stress_add_of_strain (A := A) hp hA hΦ
  exact stress_force_identity_zeroTraceGraph (S := fun x => stress 1 (p x) (A x) + Φ x)
    hS hF hTests w

/-- The operator-valued gradient has the divergence of the original graph jet. -/
theorem pressureTestGradient_divergence_ae {U : Set Cartesian} (w : zeroTraceGraph U) :
    (fun x => divergenceOf (pressureTestGradient U w x)) =ᵐ[volume.restrict U]
      restrictedDivergence U w := by
  filter_upwards [pressureTestGradient_coeFn U w, pressureTestEntries_coeFn U w,
    restrictedDivergence_coeFn w] with x hD hE hDiv
  rw [hD, hE, hDiv, divergenceOf, gradientTrace_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [← cartesianFrobenius_apply, ContinuousLinearEquiv.apply_symm_apply]

private theorem norm_frobenius_sq (A : Cartesian →L[ℝ] Cartesian) :
    ‖cartesianFrobenius A‖ ^ 2 = gradientDensity A := by
  rw [EuclideanSpace.real_norm_sq_eq, gradientDensity]
  change (∑ ij : Fin 3 × Fin 3, cartesianFrobenius A ij ^ 2) =
    ∑ j : Fin 3, ‖A (EuclideanSpace.single j 1)‖ ^ 2
  simp_rw [Fintype.sum_prod_type, cartesianFrobenius_apply, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

/-- The restricted test's velocity and full Frobenius derivative energy are bounded by the graph norm. -/
theorem pressureTest_volumeEnergy_le (U : Set Cartesian) (w : SobolevJet) :
    (∫ x in U, gradientDensity (pressureTestGradient U w x)) +
      (∫ x in U, ‖pressureTestVelocity U w x‖ ^ 2) ≤ ‖w‖ ^ 2 := by
  have hE : ‖pressureTestEntries U w‖ ^ 2 = ∫ x in U, gradientDensity (pressureTestGradient U w x) := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    apply integral_congr_ae
    filter_upwards [pressureTestGradient_coeFn U w] with x hx
    rw [real_inner_self_eq_norm_sq, hx, ← norm_frobenius_sq, ContinuousLinearEquiv.apply_symm_apply]
  have hV : ‖pressureTestVelocity U w‖ ^ 2 = ∫ x in U, ‖pressureTestVelocity U w x‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    exact integral_congr_ae (Eventually.of_forall fun _ => real_inner_self_eq_norm_sq _)
  have hEnorm : ‖pressureTestEntries U w‖ ≤ ‖w.snd‖ := norm_Lp_toLp_restrict_le U w.snd
  have hVnorm : ‖pressureTestVelocity U w‖ ≤ ‖w.fst‖ := norm_Lp_toLp_restrict_le U w.fst
  rw [← hE, ← hV, WithLp.prod_norm_sq_eq_of_L2, add_comm (‖w.fst‖ ^ 2)]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hEnorm 2) (pow_le_pow_left₀ (norm_nonneg _) hVnorm 2)

end

end DropFormation.Manuscript.AppB.Lemma01PressureClosure
