import DropFormation.Manuscript.AppA.Lemma01JetIdentity
import DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
import DropFormation.Manuscript.AppB.Lemma01StressAction

/-!
# Pullback of periodic bulk fields in Lemma 7.2

The scalar pullback composes with the spatial transformation. The velocity
and its derivative also transform by the inverse isometry on values and by
orthogonal conjugation on the gradient.
-/

namespace DropFormation.Manuscript.S07.Lemma02PeriodicBulkPull

open MeasureTheory
open AppA.Lemma01JetIdentity AppA.Lemma01PeriodicGraph AppA.Lemma01ZeroTraceGraph
open AppA.Lemma03PhysicalGradient
open AppB.Lemma01AverageL2 AppB.Lemma01StressAction AppB.Lemma01TensorAverage
open AppC.Lemma02Stress
open scoped ENNReal InnerProductSpace

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

theorem gradientOperator_eq_frobenius_symm (D : FrobeniusGradient) :
    gradientOperator D = cartesianFrobenius.symm D := by
  let A := cartesianFrobenius.symm D
  have hRecovery := gradientOperator_gradientEntries (⇑A) (0 : Cartesian)
  rwa [← cartesianFrobenius_fderiv, A.fderiv,
    show cartesianFrobenius A = D from cartesianFrobenius.apply_symm_apply D] at hRecovery

/-- Orthogonal conjugation on the Frobenius coordinates of a derivative. -/
def pullFrobenius (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) : FrobeniusGradient →L[ℝ] FrobeniusGradient :=
  cartesianFrobenius.toContinuousLinearMap.comp
    ((tensorConjugation A).toContinuousLinearMap.comp gradientOperator)

theorem pullFrobenius_apply (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : FrobeniusGradient) :
    pullFrobenius A D = cartesianFrobenius (tensorConjugation A (gradientOperator D)) := rfl

theorem gradientOperator_pullFrobenius (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (D : FrobeniusGradient) :
    gradientOperator (pullFrobenius A D) = tensorConjugation A (gradientOperator D) := by
  rw [pullFrobenius_apply, gradientOperator_eq_frobenius_symm, cartesianFrobenius.symm_apply_apply]

private theorem frobeniusInner_eq_pairing (D E : Tensor) :
    ⟪cartesianFrobenius D, cartesianFrobenius E⟫_ℝ = frobeniusPairing D E := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, cartesianFrobenius_apply, frobeniusPairing]
  exact Finset.sum_comm

theorem norm_pullFrobenius (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : FrobeniusGradient) :
    ‖pullFrobenius A D‖ = ‖D‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [pullFrobenius_apply, ← real_inner_self_eq_norm_sq, frobeniusInner_eq_pairing,
    frobeniusPairing_tensorConjugation, ← frobeniusInner_eq_pairing,
    gradientOperator_eq_frobenius_symm, cartesianFrobenius.apply_symm_apply, real_inner_self_eq_norm_sq]

theorem pullFrobenius_comp_apply (A B : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : FrobeniusGradient) :
    pullFrobenius A (pullFrobenius B D) = pullFrobenius (A.trans B) D := by
  have hConj (T : Tensor) :
      tensorConjugation A (tensorConjugation B T) = tensorConjugation (A.trans B) T := by
    ext x : 1
    rfl
  calc
    _ = cartesianFrobenius (tensorConjugation A (gradientOperator (pullFrobenius B D))) :=
      pullFrobenius_apply A _
    _ = _ := by
      rw [gradientOperator_pullFrobenius, hConj, pullFrobenius_apply]

theorem gradientTrace_pullFrobenius (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : FrobeniusGradient) :
    gradientTrace (pullFrobenius A D) = gradientTrace D := by
  have hTrace (T : Tensor) : gradientTrace (cartesianFrobenius T) = divergenceOf T := by
    simp only [gradientTrace_apply, cartesianFrobenius_apply, divergenceOf]
  rw [pullFrobenius_apply, hTrace, divergenceOf_tensorConjugation, ← hTrace,
    gradientOperator_eq_frobenius_symm, cartesianFrobenius.apply_symm_apply]

theorem pullFrobenius_adjoint (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : FrobeniusGradient) :
    pullFrobenius A (cartesianFrobenius (ContinuousLinearMap.adjoint (gradientOperator D))) =
      cartesianFrobenius (ContinuousLinearMap.adjoint (gradientOperator (pullFrobenius A D))) := by
  rw [gradientOperator_pullFrobenius, pullFrobenius_apply, gradientOperator_eq_frobenius_symm,
    cartesianFrobenius.symm_apply_apply, tensorConjugation_adjoint]

theorem pullFrobenius_strain (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : FrobeniusGradient) :
    pullFrobenius A (cartesianFrobenius (strain (gradientOperator D))) =
      cartesianFrobenius (strain (gradientOperator (pullFrobenius A D))) := by
  rw [gradientOperator_pullFrobenius, pullFrobenius_apply, gradientOperator_eq_frobenius_symm,
    cartesianFrobenius.symm_apply_apply, tensorConjugation_strain]

variable {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} {g k : PeriodicSpace L → PeriodicSpace L}

private abbrev tubeMeasure (h : AddCircle L → ℝ) : Measure (PeriodicSpace L) :=
  volume.restrict (tube h)

private abbrev PeriodicLp (E : Type*) [NormedAddCommGroup E] (h : AddCircle L → ℝ) :=
  Lp E 2 (tubeMeasure h)

variable (hG : MeasurePreserving g (tubeMeasure h) (tubeMeasure h))

/-- Scalar pullback on the physical tube. -/
def scalarPull : PeriodicLp ℝ h →L[ℝ] PeriodicLp ℝ h :=
  (Lp.compMeasurePreservingₗᵢ ℝ g hG).toContinuousLinearMap

theorem scalarPull_coeFn (q : PeriodicLp ℝ h) :
    scalarPull hG q =ᵐ[tubeMeasure h] fun x ↦ q (g x) :=
  Lp.coeFn_compMeasurePreserving q hG

theorem norm_scalarPull (q : PeriodicLp ℝ h) : ‖scalarPull hG q‖ = ‖q‖ :=
  Lp.norm_compMeasurePreserving q hG

theorem isometry_scalarPull : Isometry (scalarPull hG) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_scalarPull hG)

def scalarPullIsometry : PeriodicLp ℝ h →ₗᵢ[ℝ] PeriodicLp ℝ h where
  toLinearMap := (scalarPull hG).toLinearMap
  norm_map' := norm_scalarPull hG

private def pullWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : E →L[ℝ] E) :
    PeriodicLp E h →L[ℝ] PeriodicLp E h :=
  (T.compLpL 2 (tubeMeasure h)).comp
    (Lp.compMeasurePreservingₗᵢ ℝ g hG).toContinuousLinearMap

private theorem pullWith_coeFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (u : PeriodicLp E h) :
    pullWith hG T u =ᵐ[tubeMeasure h] fun x ↦ T (u (g x)) := by
  let v := Lp.compMeasurePreserving g hG u
  change T.compLpL 2 (tubeMeasure h) v =ᵐ[tubeMeasure h] fun x ↦ T (u (g x))
  exact (T.coeFn_compLpL v).trans ((Lp.coeFn_compMeasurePreserving u hG).fun_comp T)

private theorem norm_pullWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : E →L[ℝ] E) (hT : ∀ z, ‖T z‖ = ‖z‖) (u : PeriodicLp E h) :
    ‖pullWith hG T u‖ = ‖u‖ := by
  calc
    ‖pullWith hG T u‖ = ‖Lp.compMeasurePreserving g hG u‖ := by
      rw [Lp.norm_def, Lp.norm_def]
      apply congrArg ENNReal.toReal
      apply eLpNorm_congr_norm_ae
      filter_upwards [pullWith_coeFn hG T u, Lp.coeFn_compMeasurePreserving u hG] with x hx hy
      rw [hx, hy, hT]
      rfl
    _ = ‖u‖ := Lp.norm_compMeasurePreserving u hG

/-- Pull back the velocity and apply the inverse isometry to its values. -/
def velocityPull (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    PeriodicLp Cartesian h →L[ℝ] PeriodicLp Cartesian h :=
  pullWith hG A.symm.toContinuousLinearEquiv.toContinuousLinearMap

theorem velocityPull_coeFn (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (u : PeriodicLp Cartesian h) :
    velocityPull hG A u =ᵐ[tubeMeasure h] fun x ↦ A.symm (u (g x)) :=
  pullWith_coeFn hG A.symm.toContinuousLinearEquiv.toContinuousLinearMap u

theorem norm_velocityPull (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (u : PeriodicLp Cartesian h) :
    ‖velocityPull hG A u‖ = ‖u‖ :=
  norm_pullWith hG A.symm.toContinuousLinearEquiv.toContinuousLinearMap A.symm.norm_map u

theorem isometry_velocityPull (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    Isometry (velocityPull hG A) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_velocityPull hG A)

def velocityPullIsometry (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    PeriodicLp Cartesian h →ₗᵢ[ℝ] PeriodicLp Cartesian h where
  toLinearMap := (velocityPull hG A).toLinearMap
  norm_map' := norm_velocityPull hG A

/-- Pull back the weak gradient and conjugate each derivative. -/
def gradientPull (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    PeriodicLp FrobeniusGradient h →L[ℝ] PeriodicLp FrobeniusGradient h :=
  pullWith hG (pullFrobenius A)

theorem gradientPull_coeFn (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : PeriodicLp FrobeniusGradient h) :
    gradientPull hG A D =ᵐ[tubeMeasure h] fun x ↦ pullFrobenius A (D (g x)) :=
  pullWith_coeFn hG (pullFrobenius A) D

theorem norm_gradientPull (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) (D : PeriodicLp FrobeniusGradient h) :
    ‖gradientPull hG A D‖ = ‖D‖ :=
  norm_pullWith hG (pullFrobenius A) (norm_pullFrobenius A) D

theorem isometry_gradientPull (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    Isometry (gradientPull hG A) :=
  AddMonoidHomClass.isometry_of_norm _ (norm_gradientPull hG A)

def gradientPullIsometry (A : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    PeriodicLp FrobeniusGradient h →ₗᵢ[ℝ] PeriodicLp FrobeniusGradient h where
  toLinearMap := (gradientPull hG A).toLinearMap
  norm_map' := norm_gradientPull hG A

theorem scalarPull_comp (hK : MeasurePreserving k (tubeMeasure h) (tubeMeasure h)) :
    (scalarPull hG).comp (scalarPull hK) = scalarPull (hK.comp hG) := by
  ext q : 1
  exact (Lp.compMeasurePreserving_comp_apply q hK hG).symm

theorem velocityPull_comp (hK : MeasurePreserving k (tubeMeasure h) (tubeMeasure h))
    (A B : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    (velocityPull hG A).comp (velocityPull hK B) = velocityPull (hK.comp hG) (A.trans B) := by
  ext u : 1
  apply Lp.ext
  filter_upwards [velocityPull_coeFn hG A (velocityPull hK B u),
    hG.quasiMeasurePreserving.ae_eq_comp (velocityPull_coeFn hK B u),
    velocityPull_coeFn (hK.comp hG) (A.trans B) u] with x hx hy hz
  exact hx.trans ((congrArg A.symm hy).trans hz.symm)

theorem gradientPull_comp (hK : MeasurePreserving k (tubeMeasure h) (tubeMeasure h))
    (A B : Cartesian ≃ₗᵢ[ℝ] Cartesian) :
    (gradientPull hG A).comp (gradientPull hK B) = gradientPull (hK.comp hG) (A.trans B) := by
  ext D : 1
  apply Lp.ext
  filter_upwards [gradientPull_coeFn hG A (gradientPull hK B D),
    hG.quasiMeasurePreserving.ae_eq_comp (gradientPull_coeFn hK B D),
    gradientPull_coeFn (hK.comp hG) (A.trans B) D] with x hx hy hz
  calc
    _ = pullFrobenius A (gradientPull hK B D (g x)) := hx
    _ = pullFrobenius A (pullFrobenius B (D (k (g x)))) := congrArg (pullFrobenius A) hy
    _ = pullFrobenius (A.trans B) (D (k (g x))) := pullFrobenius_comp_apply A B _
    _ = _ := hz.symm

theorem gradientTrace_gradientPull (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (D : PeriodicLp FrobeniusGradient h) :
    gradientTrace.compLpL 2 (tubeMeasure h) (gradientPull hG A D) =
      scalarPull hG (gradientTrace.compLpL 2 (tubeMeasure h) D) := by
  let T := gradientTrace.compLpL 2 (tubeMeasure h)
  have hLeft := (gradientTrace.coeFn_compLpL (gradientPull hG A D)).trans
    ((gradientPull_coeFn hG A D).fun_comp gradientTrace)
  have hRight := (scalarPull_coeFn hG (T D)).trans
    (hG.quasiMeasurePreserving.ae_eq_comp (gradientTrace.coeFn_compLpL D))
  apply Lp.ext
  filter_upwards [hLeft, hRight] with x hx hy
  exact hx.trans ((gradientTrace_pullFrobenius A (D (g x))).trans hy.symm)

theorem scalarPull_eq_self_iff (q : PeriodicLp ℝ h) :
    scalarPull hG q = q ↔ ∀ᵐ x ∂tubeMeasure h, q (g x) = q x := by
  constructor
  · intro hFixed
    have hRep := scalarPull_coeFn hG q
    rw [hFixed] at hRep
    exact hRep.symm
  · intro hEq
    exact Lp.ext ((scalarPull_coeFn hG q).trans hEq)

theorem velocityPull_eq_self_iff (A : Cartesian ≃ₗᵢ[ℝ] Cartesian)
    (u : PeriodicLp Cartesian h) :
    velocityPull hG A u = u ↔ ∀ᵐ x ∂tubeMeasure h, u (g x) = A (u x) := by
  constructor
  · intro hFixed
    have hRep := velocityPull_coeFn hG A u
    rw [hFixed] at hRep
    filter_upwards [hRep] with x hx
    simpa only [LinearIsometryEquiv.apply_symm_apply] using (congrArg A hx).symm
  · intro hEq
    apply Lp.ext
    filter_upwards [velocityPull_coeFn hG A u, hEq] with x hx hy
    rw [hx, hy, LinearIsometryEquiv.symm_apply_apply]

end

end DropFormation.Manuscript.S07.Lemma02PeriodicBulkPull
