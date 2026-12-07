import DropFormation.Manuscript.AppA.Lemma05ShiftedWeakForm
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.Holder

/-!
# Norm dependence of the charted mixed operator

The inverse differential acts on the weak velocity gradient from the
right. The volume weight multiplies the strain and divergence pairings.
These operations are continuous in the essential supremum norm of their
coefficients, and smooth families of coefficients give smooth families
of mixed operators.
-/

namespace DropFormation.Manuscript.AppA.Lemma05ChartMixedOperator

open MeasureTheory ContinuousLinearMap InnerProductSpace
open Lemma05CapHilbert Lemma05MixedInverse Lemma05ShiftedWeakForm Lemma03PhysicalGradient
open Lemma02ZeroTrace (ScalarLp strainLp divergenceLp)
open scoped ContDiff ENNReal InnerProductSpace

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩
local instance (Q : Set Cartesian) : NormedAddCommGroup ↥(CapVelocity Q) :=
  Submodule.normedAddCommGroup _
local instance (Q : Set Cartesian) : NormedSpace ℝ ↥(CapVelocity Q) :=
  Submodule.normedSpace _
local instance (Q : Set Cartesian) :
    NormedAddCommGroup (↥(CapVelocity Q) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance (Q : Set Cartesian) :
    NormedSpace ℝ (↥(CapVelocity Q) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace
local instance (Q : Set Cartesian) :
    NormedAddCommGroup (↥(CapVelocity Q) →L[ℝ] ↥(CapVelocity Q) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedAddCommGroup
local instance (Q : Set Cartesian) :
    NormedSpace ℝ (↥(CapVelocity Q) →L[ℝ] ↥(CapVelocity Q) →L[ℝ] ℝ) :=
  ContinuousLinearMap.toNormedSpace

abbrev ChartMatrix := Cartesian →L[ℝ] Cartesian

abbrev MatrixCoefficient (Q : Set Cartesian) := Lp ChartMatrix ⊤ (volume.restrict Q)

abbrev ScalarCoefficient (Q : Set Cartesian) := Lp ℝ ⊤ (volume.restrict Q)

private def rightComposition : ChartMatrix →L[ℝ] ChartMatrix →L[ℝ] ChartMatrix :=
  (compL ℝ Cartesian Cartesian Cartesian).flip

private def precomposeAt {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (P : A →L[ℝ] B) : (B →L[ℝ] C) →L[ℝ] A →L[ℝ] C :=
  LinearMap.mkContinuous
    { toFun := fun D => D.comp P
      map_add' := fun D E => by ext x; rfl
      map_smul' := fun t D => by ext x; rfl }
    ‖P‖ (fun D => by
      change ‖D.comp P‖ ≤ ‖P‖ * ‖D‖
      rw [mul_comm]
      exact D.opNorm_comp_le P)

/-- The physical gradient of a pullback, as a bounded operator in the inverse differential. -/
def chartGradient (Q : Set Cartesian) :
    MatrixCoefficient Q →L[ℝ] CapVelocity Q →L[ℝ] OperatorGradientLp Q :=
  (precomposeAt (C := OperatorGradientLp Q) (operatorGradientProjection Q)).comp
    (rightComposition.holderL (volume.restrict Q) ⊤ 2 2)

theorem chartGradient_ae (Q : Set Cartesian) (J : MatrixCoefficient Q) (v : CapVelocity Q) :
    chartGradient Q J v =ᵐ[volume.restrict Q]
      fun x => (operatorGradientProjection Q v x).comp (J x) :=
  rightComposition.coeFn_holder (r := 2) J (operatorGradientProjection Q v)

def chartStrain (Q : Set Cartesian) :
    MatrixCoefficient Q →L[ℝ] CapVelocity Q →L[ℝ] FrobeniusLp Q :=
  let S := (cartesianFrobenius.toContinuousLinearMap.compLpL 2 (volume.restrict Q)).comp (strainLp Q)
  ((compL ℝ (CapVelocity Q) (OperatorGradientLp Q) (FrobeniusLp Q)) S).comp (chartGradient Q)

theorem chartStrain_ae (Q : Set Cartesian) (J : MatrixCoefficient Q) (v : CapVelocity Q) :
    chartStrain Q J v =ᵐ[volume.restrict Q] fun x =>
      cartesianFrobenius (strain ((operatorGradientProjection Q v x).comp (J x))) := by
  refine (cartesianFrobenius.toContinuousLinearMap.coeFn_compLpL (p := 2)
    (strainLp Q (chartGradient Q J v))).trans ?_
  filter_upwards [Lemma02ZeroTrace.strainLp_ae Q (chartGradient Q J v), chartGradient_ae Q J v] with x hS hG
  simp only [ContinuousLinearEquiv.coe_coe, hS, hG]

def chartDivergence (Q : Set Cartesian) :
    MatrixCoefficient Q →L[ℝ] CapVelocity Q →L[ℝ] ScalarLp Q :=
  ((compL ℝ (CapVelocity Q) (OperatorGradientLp Q) (ScalarLp Q)) (divergenceLp Q)).comp (chartGradient Q)

theorem chartDivergence_ae (Q : Set Cartesian) (J : MatrixCoefficient Q) (v : CapVelocity Q) :
    chartDivergence Q J v =ᵐ[volume.restrict Q]
      fun x => divergenceOf ((operatorGradientProjection Q v x).comp (J x)) := by
  refine (Lemma02ZeroTrace.divergenceLp_ae Q (chartGradient Q J v)).trans ?_
  exact (chartGradient_ae Q J v).mono fun x hx => congrArg divergenceOf hx

/-- Multiplication of an L² field by an essentially bounded scalar coefficient. -/
def weightField (Q : Set Cartesian) (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] :
    ScalarCoefficient Q →L[ℝ] Lp H 2 (volume.restrict Q) →L[ℝ] Lp H 2 (volume.restrict Q) :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).holderL (volume.restrict Q) ⊤ 2 2

theorem weightField_ae (Q : Set Cartesian) {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (w : ScalarCoefficient Q) (g : Lp H 2 (volume.restrict Q)) :
    weightField Q H w g =ᵐ[volume.restrict Q] fun x => w x • g x :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] H →L[ℝ] H).coeFn_holder (r := 2) w g

private def realAdjoint {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    (V →L[ℝ] H) →L[ℝ] H →L[ℝ] V :=
  let adjointEquiv := ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := H)
  { toFun := adjointEquiv
    map_add' := map_add adjointEquiv
    map_smul' := fun r A => by
      change adjointEquiv (r • A) = r • adjointEquiv A
      simpa only [starRingEnd_apply, star_trivial] using map_smulₛₗ adjointEquiv r A
    cont := adjointEquiv.continuous }

private def innerOfMaps {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R S : V →L[ℝ] H) : V →L[ℝ] V →L[ℝ] ℝ :=
  (innerSL ℝ).comp ((realAdjoint S).comp R)

private theorem innerOfMaps_apply {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (R S : V →L[ℝ] H) (u v : V) :
    innerOfMaps R S u v = ⟪R u, S v⟫_ℝ := S.adjoint_inner_left v (R u)

private theorem contDiffAt_innerOfMaps {T V H : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {R S : T → V →L[ℝ] H} {n : ℕ∞ω} {t₀ : T}
    (hR : ContDiffAt ℝ n R t₀) (hS : ContDiffAt ℝ n S t₀) :
    ContDiffAt ℝ n (fun t => innerOfMaps (R t) (S t)) t₀ := by
  have hAdj : ContDiffAt ℝ n (fun t => realAdjoint (S t)) t₀ :=
    (realAdjoint (V := V) (H := H)).contDiff.contDiffAt.comp t₀ hS
  exact (contDiffAt_const (c := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ))).clm_comp (hAdj.clm_comp hR)

private def pressureLoadLinear {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [CompleteSpace V] [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P] :
    (V →L[ℝ] P) →L[ℝ] P →L[ℝ] V →L[ℝ] ℝ :=
  ((compL ℝ P V (V →L[ℝ] ℝ)) (innerSL ℝ)).comp realAdjoint

set_option maxHeartbeats 600000 in
theorem contDiffAt_mixedOperator {T V P : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]
    {A : T → V →L[ℝ] V →L[ℝ] ℝ} {D : T → V →L[ℝ] P} {n : ℕ∞ω} {t₀ : T}
    (hA : ContDiffAt ℝ n A t₀) (hD : ContDiffAt ℝ n D t₀) :
    ContDiffAt ℝ n (fun t => mixedOperator (A t) (D t)) t₀ := by
  let p (t : T) := (A t).comp (fst ℝ V P) - (pressureLoadLinear (D t)).comp (snd ℝ V P)
  let d (t : T) := (D t).comp (fst ℝ V P)
  have hAdj : ContDiffAt ℝ n (fun t => realAdjoint (D t)) t₀ :=
    (realAdjoint (V := V) (H := P)).contDiff.contDiffAt.comp t₀ hD
  have hLoad : ContDiffAt ℝ n (fun t => pressureLoadLinear (D t)) t₀ :=
    (contDiffAt_const (c := (innerSL ℝ : V →L[ℝ] V →L[ℝ] ℝ))).clm_comp hAdj
  have hp : ContDiffAt ℝ n p t₀ := (hA.clm_comp contDiffAt_const).sub
    (hLoad.clm_comp contDiffAt_const)
  have hd : ContDiffAt ℝ n d t₀ := hD.clm_comp contDiffAt_const
  let E : (((V × P) →L[ℝ] (V →L[ℝ] ℝ)) × ((V × P) →L[ℝ] P)) ≃ₗᵢ[ℝ]
      ((V × P) →L[ℝ] (V →L[ℝ] ℝ) × P) := prodₗᵢ ℝ
  have h : (fun t => mixedOperator (A t) (D t)) = fun t => E (p t, d t) := by
    funext t
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    apply Prod.ext
    · apply ContinuousLinearMap.ext
      intro w
      rw [mixedOperator_momentum]
      change A t u w - ⟪v, D t w⟫_ℝ = A t u w - ⟪(D t).adjoint v, w⟫_ℝ
      rw [(D t).adjoint_inner_left]
    · exact mixedOperator_divergence (A t) (D t) u v
  rw [h]
  have hE : IsBoundedLinearMap ℝ (fun q : (((V × P) →L[ℝ] (V →L[ℝ] ℝ)) × ((V × P) →L[ℝ] P)) => E q) :=
    { map_add := E.map_add
      map_smul := E.map_smul
      bound := ⟨1, zero_lt_one, fun q => by rw [one_mul]; exact (E.norm_map q).le⟩ }
  exact hE.contDiff.contDiffAt.comp t₀ (hp.prodMk hd)

/-- The transformed viscous form plus the volume-weighted shift. -/
def chartForm (Q : Set Cartesian) (η : ℝ) (J : MatrixCoefficient Q)
    (w shift : ScalarCoefficient Q) : CapVelocity Q →L[ℝ] CapVelocity Q →L[ℝ] ℝ :=
  (2 * η) • innerOfMaps ((weightField Q _ w).comp (chartStrain Q J)) (chartStrain Q J) +
    innerOfMaps ((weightField Q _ shift).comp (velocityProjection Q)) (velocityProjection Q)

theorem chartForm_apply (Q : Set Cartesian) (η : ℝ) (J : MatrixCoefficient Q)
    (w shift : ScalarCoefficient Q) (u v : CapVelocity Q) :
    chartForm Q η J w shift u v =
      2 * η * ⟪weightField Q _ w (chartStrain Q J u), chartStrain Q J v⟫_ℝ +
      ⟪weightField Q _ shift (velocityProjection Q u), velocityProjection Q v⟫_ℝ := by
  simp only [chartForm, add_apply, smul_apply, innerOfMaps_apply, smul_eq_mul, comp_apply]

set_option maxHeartbeats 500000 in
theorem chartForm_eq_integrals (Q : Set Cartesian) (η : ℝ) (J : MatrixCoefficient Q)
    (w shift : ScalarCoefficient Q) (u v : CapVelocity Q) :
    chartForm Q η J w shift u v =
      2 * η * (∫ x in Q, w x *
        ⟪cartesianFrobenius (strain ((operatorGradientProjection Q u x).comp (J x))),
         cartesianFrobenius (strain ((operatorGradientProjection Q v x).comp (J x)))⟫_ℝ) +
      ∫ x in Q, shift x * ⟪velocityProjection Q u x, velocityProjection Q v x⟫_ℝ := by
  have hS : ⟪weightField Q _ w (chartStrain Q J u), chartStrain Q J v⟫_ℝ =
      ∫ x in Q, w x *
        ⟪cartesianFrobenius (strain ((operatorGradientProjection Q u x).comp (J x))),
         cartesianFrobenius (strain ((operatorGradientProjection Q v x).comp (J x)))⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightField_ae Q w (chartStrain Q J u),
      chartStrain_ae Q J u, chartStrain_ae Q J v] with x hw hu hv
    change ⟪weightField Q _ w (chartStrain Q J u) x, chartStrain Q J v x⟫_ℝ = _
    rw [hw, hu, hv, real_inner_smul_left]
  have hR : ⟪weightField Q _ shift (velocityProjection Q u), velocityProjection Q v⟫_ℝ =
      ∫ x in Q, shift x * ⟪velocityProjection Q u x, velocityProjection Q v x⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightField_ae Q shift (velocityProjection Q u)] with x hx
    change ⟪weightField Q _ shift (velocityProjection Q u) x, velocityProjection Q v x⟫_ℝ = _
    rw [hx, real_inner_smul_left]
  exact (chartForm_apply Q η J w shift u v).trans (congrArg₂ (fun a b : ℝ => 2 * η * a + b) hS hR)

/-- The mixed map with the determinant-weighted divergence and pressure coupling. -/
def chartMixedOperator (Q : Set Cartesian) (η : ℝ) (J : MatrixCoefficient Q)
    (w shift : ScalarCoefficient Q) :
    (CapVelocity Q × ScalarLp Q) →L[ℝ] (CapVelocity Q →L[ℝ] ℝ) × ScalarLp Q :=
  mixedOperator (chartForm Q η J w shift) ((weightField Q ℝ w).comp (chartDivergence Q J))

theorem chartMixedOperator_momentum (Q : Set Cartesian) (η : ℝ) (J : MatrixCoefficient Q)
    (w shift : ScalarCoefficient Q) (u v : CapVelocity Q) (p : ScalarLp Q) :
    (chartMixedOperator Q η J w shift (u, p)).1 v = chartForm Q η J w shift u v -
      ∫ x in Q, p x * (w x * divergenceOf ((operatorGradientProjection Q v x).comp (J x))) := by
  have hIntegral : ⟪p, weightField Q ℝ w (chartDivergence Q J v)⟫_ℝ =
      ∫ x in Q, p x * (w x * divergenceOf ((operatorGradientProjection Q v x).comp (J x))) := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [weightField_ae Q w (chartDivergence Q J v), chartDivergence_ae Q J v] with x hw hD
    change ⟪p x, weightField Q ℝ w (chartDivergence Q J v) x⟫_ℝ = _
    rw [hw, hD, Real.inner_apply, smul_eq_mul]
  exact (mixedOperator_momentum (chartForm Q η J w shift)
    ((weightField Q ℝ w).comp (chartDivergence Q J)) u p v).trans
    (congrArg (fun f : ℝ => chartForm Q η J w shift u v - f) hIntegral)

set_option maxHeartbeats 500000 in
/-- At the identity chart the weighted operator is the physical shifted
mixed operator used as the base point in the local inversion. -/
theorem chartMixedOperator_eq_shiftedOperator {Q : Set Cartesian} (η : ℝ)
    (J : MatrixCoefficient Q) (w shift : ScalarCoefficient Q) {ρ : Cartesian → ℝ}
    (hJ : ∀ᵐ x ∂volume.restrict Q, J x = ContinuousLinearMap.id ℝ Cartesian)
    (hw : ∀ᵐ x ∂volume.restrict Q, w x = 1)
    (hs : ∀ᵐ x ∂volume.restrict Q, shift x = ρ x)
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Q))
    (hPos : ∀ x, 0 ≤ ρ x) :
    chartMixedOperator Q η J w shift = mixedOperator (shiftedForm η hρ) (divergence Q) := by
  have hForm : chartForm Q η J w shift = shiftedForm η hρ := by
    apply ContinuousLinearMap.ext
    intro u
    apply ContinuousLinearMap.ext
    intro v
    have hS : (∫ x in Q, w x *
        ⟪cartesianFrobenius (strain ((operatorGradientProjection Q u x).comp (J x))),
         cartesianFrobenius (strain ((operatorGradientProjection Q v x).comp (J x)))⟫_ℝ) =
        ∫ x in Q, AppC.Lemma02Stress.frobeniusPairing (strain (operatorGradientProjection Q u x))
          (operatorGradientProjection Q v x) := by
      apply integral_congr_ae
      filter_upwards [hJ, hw] with x hJx hwx
      simp only [hJx, hwx, comp_id, one_mul, frobeniusInner_eq_pairing, strain_pairing_strain]
    have hR : (∫ x in Q, shift x * ⟪velocityProjection Q u x, velocityProjection Q v x⟫_ℝ) =
        ∫ x in Q, ρ x * ⟪velocityProjection Q u x, velocityProjection Q v x⟫_ℝ :=
      integral_congr_ae (hs.mono fun x hx =>
        congrArg (fun c : ℝ => c * ⟪velocityProjection Q u x, velocityProjection Q v x⟫_ℝ) hx)
    exact ((chartForm_eq_integrals Q η J w shift u v).trans
      (congrArg₂ (fun a b : ℝ => 2 * η * a + b) hS hR)).trans
      (shiftedForm_eq_integrals η hρ hPos u v).symm
  have hD : (weightField Q ℝ w).comp (chartDivergence Q J) = divergence Q := by
    apply ContinuousLinearMap.ext
    intro v
    apply Lp.ext
    filter_upwards [weightField_ae Q w (chartDivergence Q J v), chartDivergence_ae Q J v,
      divergence_ae v, hJ, hw] with x hWeight hChart hDiv hxJ hxw
    change weightField Q ℝ w (chartDivergence Q J v) x = divergence Q v x
    rw [hWeight, hChart, hDiv, hxJ, hxw, comp_id, one_smul]
  exact congrArg₂ (fun a d => mixedOperator a d) hForm hD

set_option maxHeartbeats 800000 in
theorem contDiffAt_chartMixedOperator {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (Q : Set Cartesian) (η : ℝ)
    {J : T → MatrixCoefficient Q} {w shift : T → ScalarCoefficient Q} {n : ℕ∞ω} {t₀ : T}
    (hJ : ContDiffAt ℝ n J t₀) (hw : ContDiffAt ℝ n w t₀)
    (hs : ContDiffAt ℝ n shift t₀) :
    ContDiffAt ℝ n (fun t => chartMixedOperator Q η (J t) (w t) (shift t)) t₀ := by
  have hStrain := (contDiffAt_const (c := chartStrain Q)).clm_apply hJ
  have hStrainWeighted :=
    ((contDiffAt_const (c := weightField Q Lemma01ZeroTraceGraph.FrobeniusGradient)).clm_apply hw).clm_comp
      hStrain
  have hShift :=
    ((contDiffAt_const (c := weightField Q Cartesian)).clm_apply hs).clm_comp
      (contDiffAt_const (c := velocityProjection Q))
  have hDiv := ((contDiffAt_const (c := weightField Q ℝ)).clm_apply hw).clm_comp
    ((contDiffAt_const (c := chartDivergence Q)).clm_apply hJ)
  exact contDiffAt_mixedOperator
    (((contDiffAt_const (c := 2 * η)).smul (contDiffAt_innerOfMaps hStrainWeighted hStrain)).add
      (contDiffAt_innerOfMaps hShift (contDiffAt_const (c := velocityProjection Q)))) hDiv

theorem contDiffAt_chartMixedSolve {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (Q : Set Cartesian) (η : ℝ)
    {J : T → MatrixCoefficient Q} {w shift : T → ScalarCoefficient Q}
    {b : T → (CapVelocity Q →L[ℝ] ℝ) × ScalarLp Q} {n : ℕ∞ω} {t₀ : T}
    (hJ : ContDiffAt ℝ n J t₀) (hw : ContDiffAt ℝ n w t₀)
    (hs : ContDiffAt ℝ n shift t₀) (hb : ContDiffAt ℝ n b t₀)
    (hInv : (chartMixedOperator Q η (J t₀) (w t₀) (shift t₀)).IsInvertible) :
    ContDiffAt ℝ n (fun t => (chartMixedOperator Q η (J t) (w t) (shift t)).inverse (b t)) t₀ := by
  have hInvMap :
      ContDiffAt ℝ n
        (ContinuousLinearMap.inverse :
          ((↥(CapVelocity Q) × ↥(ScalarLp Q)) →L[ℝ] (↥(CapVelocity Q) →L[ℝ] ℝ) × ↥(ScalarLp Q)) →
            ((↥(CapVelocity Q) →L[ℝ] ℝ) × ↥(ScalarLp Q)) →L[ℝ] ↥(CapVelocity Q) × ↥(ScalarLp Q))
        (chartMixedOperator Q η (J t₀) (w t₀) (shift t₀)) :=
    hInv.contDiffAt_map_inverse
  exact (hInvMap.comp t₀ (contDiffAt_chartMixedOperator Q η hJ hw hs)).clm_apply hb

end

end DropFormation.Manuscript.AppA.Lemma05ChartMixedOperator
