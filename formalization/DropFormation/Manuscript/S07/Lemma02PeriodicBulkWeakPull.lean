import DropFormation.Manuscript.S07.Lemma02PeriodicBulkPull
import DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
import DropFormation.Manuscript.AppA.Lemma03AffineTransport
import DropFormation.Manuscript.AppB.Lemma01TensorAverage

/-!
# Orthogonal pullback in the periodic weak H¹ space

The Cartesian weak chain rule transports the derivative on the covering
tube. A compact test support lets us use the quotient L² representatives
of the pulled velocity and gradient in that identity.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicBulkWeakPull

open Function MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open DropFormation.Manuscript.AppA.Lemma03AffineTransport
open DropFormation.Manuscript.AppA.Lemma03EndExtension
open DropFormation.Manuscript.AppA.Lemma03LocalMollify
open DropFormation.Manuscript.AppA.Lemma03PhysicalH1
open DropFormation.Manuscript.AppB.Lemma01TensorAverage
open DropFormation.Manuscript.S07.Lemma02PeriodicBulkPull

noncomputable section

private theorem preimage_liftedTube_orthogonal {L : ℝ} (h : AddCircle L → ℝ)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2) :
    (A : Cartesian → Cartesian) ⁻¹' liftedTube h = liftedTube h := by
  have hNorm (x : Cartesian) : ‖(periodicProjection L (A x)).1‖ = ‖(periodicProjection L x).1‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have hFull := congrArg (fun r : ℝ ↦ r ^ 2) (A.norm_map x)
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hAx x] at hFull
    simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    change (A x 0) ^ 2 + (A x 1) ^ 2 = (x 0) ^ 2 + (x 1) ^ 2
    exact add_right_cancel hFull
  ext x
  change ‖(periodicProjection L (A x)).1‖ < h ((A x 2 : ℝ) : AddCircle L) ↔
    ‖(periodicProjection L x).1‖ < h ((x 2 : ℝ) : AddCircle L)
  rw [hNorm x, hAx x]

set_option maxHeartbeats 600000 in
/-- Horizontal orthogonal pullback conjugates the weak derivative on
the whole covering tube. -/
theorem weakDerivative_liftedOrthogonalPull {L : ℝ} {h : AddCircle L → ℝ} (hc : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    {u : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume (liftedTube h) u D) :
    WeakDerivative volume (liftedTube h) (fun x ↦ A.symm (u (A x)))
      (fun x ↦ tensorConjugation A (D (A x))) := by
  let B := A.toContinuousLinearEquiv
  let U := liftedTube h
  have hChart : (affineChart B (0 : Cartesian) : Cartesian → Cartesian) = A :=
    funext fun x ↦ add_zero (A x)
  have hPre : (affineChart B (0 : Cartesian)) ⁻¹' U = U := by
    rw [hChart]
    exact preimage_liftedTube_orthogonal h A hAx
  have hPres : MeasurePreserving (affineChart B (0 : Cartesian))
      (volume : Measure Cartesian) volume :=
    measurePreserving_affineChart B 0 A.measurePreserving
  have hSpat : WeakDerivative volume U (u ∘ A)
      (fun x ↦ (D (A x)).comp B.toContinuousLinearMap) := by
    have hPull := weakDerivative_affinePullback (Ω := U) B (0 : Cartesian) hPres
      (isOpen_liftedTube hc).measurableSet hWeak
    unfold affinePullbackDerivative at hPull
    rw [hPre, hChart] at hPull
    exact hPull
  intro e ψ hψ hψK hψU
  have hTest := hSpat e ψ hψ hψK hψU
  change (∫ x in U, fderiv ℝ ψ x e • u (A x)) =
    -(∫ x in U, ψ x • D (A x) (A e)) at hTest
  have hLeft :
      (∫ x in U, fderiv ℝ ψ x e • A.symm (u (A x))) =
        A.symm (∫ x in U, fderiv ℝ ψ x e • u (A x)) := by
    change _ = A.symm.toLinearIsometry (∫ x in U, fderiv ℝ ψ x e • u (A x))
    rw [← A.symm.toLinearIsometry.integral_comp_comm]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      (map_smul A.symm (fderiv ℝ ψ x e) (u (A x))).symm)
  have hRight :
      (∫ x in U, ψ x • tensorConjugation A (D (A x)) e) =
        A.symm (∫ x in U, ψ x • D (A x) (A e)) := by
    change _ = A.symm.toLinearIsometry (∫ x in U, ψ x • D (A x) (A e))
    rw [← A.symm.toLinearIsometry.integral_comp_comm]
    exact integral_congr_ae (ae_of_all _ fun x ↦
      (map_smul A.symm (ψ x) (D (A x) (A e))).symm)
  change (∫ x in U, fderiv ℝ ψ x e • A.symm (u (A x))) =
    -(∫ x in U, ψ x • tensorConjugation A (D (A x)) e)
  rw [hLeft, hRight, hTest, map_neg]

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
variable {g : PeriodicSpace L → PeriodicSpace L}

open scoped ContDiff in
private theorem weakDerivative_of_ae_eq_tsupport {U : Set Cartesian}
    {u u₀ : Cartesian → Cartesian} {D D₀ : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume U u₀ D₀)
    (hExt : ∀ ⦃ψ : Cartesian → ℝ⦄,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ U →
      u =ᵐ[volume.restrict (tsupport ψ)] u₀ ∧ D =ᵐ[volume.restrict (tsupport ψ)] D₀) :
    WeakDerivative volume U u D := by
  intro e ψ hψ hψK hψU
  rcases hExt hψ hψK hψU with ⟨hValue, hGrad⟩
  have hLocal := weakDerivative_congr (weakDerivative_restrict hψU hWeak) hValue.symm hGrad.symm
  have hTest : (∫ x in tsupport ψ, fderiv ℝ ψ x e • u x) =
      -(∫ x in tsupport ψ, ψ x • D x e) :=
    hLocal e ψ hψ hψK Subset.rfl
  have hValueZero (x : Cartesian) (hx : x ∉ tsupport ψ) : fderiv ℝ ψ x e • u x = 0 := by
    rw [fderiv_of_notMem_tsupport ℝ hx]
    simp
  have hGradZero (x : Cartesian) (hx : x ∉ tsupport ψ) : ψ x • D x e = 0 := by
    rw [image_eq_zero_of_notMem_tsupport hx, zero_smul]
  have h1 : (∫ x in U, fderiv ℝ ψ x e • u x) = ∫ x in tsupport ψ, fderiv ℝ ψ x e • u x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ hValueZero x fun hx' ↦ hx (hψU hx'))).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hValueZero).symm
  have h2 : (∫ x in U, ψ x • D x e) = ∫ x in tsupport ψ, ψ x • D x e :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero
        (fun x hx ↦ hGradZero x fun hx' ↦ hx (hψU hx'))).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero hGradZero).symm
  exact h1.trans (hTest.trans (congrArg Neg.neg h2.symm))

/-- The pulled quotient velocity and gradient represent a physical
weak H¹ jet. -/
theorem periodicPull_weakDerivative (hc : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    (hg : MeasurePreserving g (volume.restrict (tube h)) (volume.restrict (tube h)))
    (hProjection : ∀ x : Cartesian, g (periodicProjection L x) = periodicProjection L (A x))
    (w : periodicH1Graph hc) :
    WeakDerivative volume (liftedTube h)
      (liftField L (velocityPull hg A (w : PeriodicSobolevJet h).fst))
      (fun x ↦ gradientOperator (liftField L (gradientPull hg A (w : PeriodicSobolevJet h).snd) x)) := by
  refine weakDerivative_of_ae_eq_tsupport
    (weakDerivative_liftedOrthogonalPull hc A hAx (periodicH1Graph_weakDerivative hc w)) ?_
  intro ψ _hψ hψK hψU
  have hP := quasiMeasurePreserving_periodicProjection_compact hc hψK hψU
  refine ⟨?_, ?_⟩
  · exact (hP.ae_eq_comp (velocityPull_coeFn hg A (w : PeriodicSobolevJet h).fst)).mono
      fun x hx ↦ hx.trans (congrArg (fun y ↦ A.symm ((w : PeriodicSobolevJet h).fst y))
        (hProjection x))
  · filter_upwards [hP.ae_eq_comp (gradientPull_coeFn hg A (w : PeriodicSobolevJet h).snd)] with x hx
    have hMatrix :
        liftField L (gradientPull hg A (w : PeriodicSobolevJet h).snd) x =
          pullFrobenius A (liftField L (w : PeriodicSobolevJet h).snd (A x)) :=
      hx.trans (congrArg (fun y ↦ pullFrobenius A ((w : PeriodicSobolevJet h).snd y))
        (hProjection x))
    exact (congrArg gradientOperator hMatrix).trans (gradientOperator_pullFrobenius A _)

/-- Orthogonal coordinate pullback and conjugation act together on
the physical periodic H¹ space. -/
def periodicJetPull (hc : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    (hg : MeasurePreserving g (volume.restrict (tube h)) (volume.restrict (tube h)))
    (hProjection : ∀ x : Cartesian, g (periodicProjection L x) = periodicProjection L (A x)) :
    periodicH1Graph hc →L[ℝ] periodicH1Graph hc :=
  let V : PeriodicSobolevJet h →L[ℝ] Lp Cartesian 2 (volume.restrict (tube h)) :=
    (velocityPull hg A).comp (WithLp.fstL 2 ℝ _ _)
  let D : PeriodicSobolevJet h →L[ℝ] Lp FrobeniusGradient 2 (volume.restrict (tube h)) :=
    (gradientPull hg A).comp (WithLp.sndL 2 ℝ _ _)
  let T : periodicH1Graph hc →L[ℝ] PeriodicSobolevJet h :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ _ _).symm.toContinuousLinearMap.comp (V.prod D)).comp
      (periodicH1Graph hc).subtypeL
  T.codRestrict (periodicH1Graph hc) (periodicPull_weakDerivative hc A hAx hg hProjection)

@[simp] theorem periodicJetPull_fst (hc : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    (hg : MeasurePreserving g (volume.restrict (tube h)) (volume.restrict (tube h)))
    (hProjection : ∀ x : Cartesian, g (periodicProjection L x) = periodicProjection L (A x))
    (w : periodicH1Graph hc) :
    (periodicJetPull hc A hAx hg hProjection w : PeriodicSobolevJet h).fst =
      velocityPull hg A (w : PeriodicSobolevJet h).fst := rfl

@[simp] theorem periodicJetPull_snd (hc : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    (hg : MeasurePreserving g (volume.restrict (tube h)) (volume.restrict (tube h)))
    (hProjection : ∀ x : Cartesian, g (periodicProjection L x) = periodicProjection L (A x))
    (w : periodicH1Graph hc) :
    (periodicJetPull hc A hAx hg hProjection w : PeriodicSobolevJet h).snd =
      gradientPull hg A (w : PeriodicSobolevJet h).snd := rfl

/-- The orthogonal pullback preserves the full H¹ graph norm. -/
theorem norm_periodicJetPull (hc : Continuous h)
    (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (hAx : ∀ x : Cartesian, A x 2 = x 2)
    (hg : MeasurePreserving g (volume.restrict (tube h)) (volume.restrict (tube h)))
    (hProjection : ∀ x : Cartesian, g (periodicProjection L x) = periodicProjection L (A x))
    (w : periodicH1Graph hc) : ‖periodicJetPull hc A hAx hg hProjection w‖ = ‖w‖ := by
  change ‖(periodicJetPull hc A hAx hg hProjection w : PeriodicSobolevJet h)‖ =
    ‖(w : PeriodicSobolevJet h)‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    periodicJetPull_fst, periodicJetPull_snd, norm_velocityPull, norm_gradientPull]

end

end DropFormation.Manuscript.S07.Lemma02PeriodicBulkWeakPull
