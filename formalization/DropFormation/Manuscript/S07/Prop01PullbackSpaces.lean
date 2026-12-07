import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.S07.Lemma03CylinderSpaces
import DropFormation.Manuscript.S07.Prop01AxialDerivative

/-!
# Standalone fixed-cylinder differential operators for Proposition 7.1

Provides the continuous linear and bilinear operators between `HolderProfile`, `TubeVel`,
`TubePres`, and `CylinderHolder` needed to assemble the pulled-back augmented Stokes
operator on the unit cylinder `cylinderClosure` for Proposition 7.1, without importing
`Lemma03PeriodicCylinder` or `S01`.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology

namespace DropFormation.Manuscript.S07.Prop01PullbackSpaces

open AppC.Prop01CylinderHolder
open Lemma02HolderBridge
open Lemma03CylinderSpaces
open Lemma03HolderProduct

section HolderEmbeddings

/-- Continuous linear inclusion `LittleHolder L k α →L[ℝ] HolderProfile L k α`. -/
def littleToHolderCLM (L : ℝ) (k : ℕ) (α : ℝ) :
    LittleHolder L k α →L[ℝ] HolderProfile L k α :=
  LinearMap.mkContinuous
    { toFun := fun f => f.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun f => by rw [one_mul]; rfl)

@[simp]
theorem littleToHolderCLM_apply {L : ℝ} {k : ℕ} {α : ℝ} (f : LittleHolder L k α) :
    littleToHolderCLM L k α f = f.val := rfl

/-- Continuous linear inclusion `HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α`. -/
def holderProfileLowerCLM {L : ℝ} (hL : 0 < L) (k : ℕ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α :=
  LinearMap.mkContinuous
    { toFun := fun f => HolderProfile.ofContDiffSucc hL hα₀ hα₁ f.property.1
      map_add' := fun _ _ => Subtype.ext rfl
      map_smul' := fun _ _ => Subtype.ext rfl }
    ((k : ℝ) + 3)
    (fun f => by
      change (holderEDist L k α f.val 0).toReal ≤ ((k : ℝ) + 3) * ‖f‖
      have hjet : ∀ j ≤ k + 1, ∀ x, |circleJet L j f.val x - circleJet L j 0 x| ≤ ‖f‖ := by
        intro j hj x
        rw [circleJet_zero, sub_zero]
        exact abs_circleJet_le_norm f hj x
      have hz : ContDiff ℝ (k + 1 : ℕ) (liftCircle L (0 : AddCircle L → ℝ)) := contDiff_const
      have hed := holderEDist_le_of_jet_bounds (k := k) hα₀ hα₁ f.property.1 hz
        (norm_nonneg f) hjet
      have hnonneg : 0 ≤ ((k : ℝ) + 3) * ‖f‖ := by positivity
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hed).trans_eq (ENNReal.toReal_ofReal hnonneg))

@[simp]
theorem holderProfileLowerCLM_apply {L : ℝ} (hL : 0 < L) (k : ℕ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (f : HolderProfile L (k + 1) α) (z : AddCircle L) :
    holderProfileLowerCLM hL k hα₀ hα₁ f z = f z := rfl

end HolderEmbeddings

section AxialLift

theorem dist_addCircle_le_abs_sub {L : ℝ} (x y : ℝ) :
    dist (x : AddCircle L) (y : AddCircle L) ≤ |x - y| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples L) (m := x - y)).trans_eq
    (Real.norm_eq_abs _)

/-- Lift a `HolderProfile L 0 ν` axially (`x ↦ f (x.1 2 : AddCircle L)`) into `CylinderHolder ν ℝ`. -/
def axialLiftCyl0CLM (L : ℝ) {ν : ℝ} (hν₀ : 0 ≤ ν) :
    HolderProfile L 0 ν →L[ℝ] CylinderHolder ν ℝ :=
  let hCont (f : HolderProfile L 0 ν) :
      Continuous (fun x : ↥cylinderClosure => f (x.1 2 : AddCircle L)) :=
    (continuous_coinduced_dom.mpr f.property.1.continuous).comp
      (continuous_quotient_mk'.comp
        ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val))
  let hSup (f : HolderProfile L 0 ν) (x : ↥cylinderClosure) :
      ‖f (x.1 2 : AddCircle L)‖ ≤ ‖f‖ := by
    change |liftCircle L f.val (x.1 2)| ≤ ‖f‖
    simpa [Real.norm_eq_abs, circleJet, iteratedDeriv_zero] using
      abs_circleJet_le_norm f le_rfl (x.1 2)
  let hInc (f : HolderProfile L 0 ν) (x y : ↥cylinderClosure) :
      ‖f (x.1 2 : AddCircle L) - f (y.1 2 : AddCircle L)‖ ≤ ‖f‖ * dist x.1 y.1 ^ ν := by
    have hSub := abs_circleJet_sub_le_norm f (x.1 2) (y.1 2)
    have hDist : dist (x.1 2 : AddCircle L) (y.1 2 : AddCircle L) ≤ dist x.1 y.1 := by
      have h1 : dist (x.1 2 : AddCircle L) (y.1 2 : AddCircle L) ≤ |x.1 2 - y.1 2| :=
        dist_addCircle_le_abs_sub _ _
      have h2 : |x.1 2 - y.1 2| ≤ dist x.1 y.1 := by
        rw [← Real.norm_eq_abs, ← PiLp.sub_apply, dist_eq_norm]
        exact PiLp.norm_apply_le (x.1 - y.1) (2 : Fin 3)
      exact h1.trans h2
    change |liftCircle L f.val (x.1 2) - liftCircle L f.val (y.1 2)| ≤ ‖f‖ * dist x.1 y.1 ^ ν
    simpa [Real.norm_eq_abs, circleJet, iteratedDeriv_zero] using
      hSub.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow dist_nonneg hDist hν₀) (norm_nonneg f))
  LinearMap.mkContinuous
    { toFun := fun f =>
        CylinderHolder.ofBounds (hCont f) ‖f‖ ‖f‖ (norm_nonneg f) (norm_nonneg f)
          (hSup f) (hInc f)
      map_add' := fun _ _ => by ext x; rfl
      map_smul' := fun _ _ => by ext x; rfl }
    2
    (fun f => (CylinderHolder.norm_ofBounds_le (hCont f) ‖f‖ ‖f‖ (norm_nonneg f) (norm_nonneg f)
      (hSup f) (hInc f)).trans_eq (by ring))

@[simp]
theorem axialLiftCyl0CLM_apply {L ν : ℝ} (hν₀ : 0 ≤ ν) (f : HolderProfile L 0 ν)
    (x : ↥cylinderClosure) :
    axialLiftCyl0CLM L hν₀ f x = f (x.1 2 : AddCircle L) := rfl

private theorem norm_axialLiftCyl0CLM_le {L ν : ℝ} (hν₀ : 0 ≤ ν) :
    ‖axialLiftCyl0CLM L hν₀‖ ≤ 2 := by
  unfold axialLiftCyl0CLM
  exact LinearMap.mkContinuous_norm_le _ zero_le_two _

private theorem norm_holderProfileLowerCLM_le {L : ℝ} (hL : 0 < L) (k : ℕ) {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ‖holderProfileLowerCLM hL k hα₀ hα₁‖ ≤ (k : ℝ) + 3 := by
  unfold holderProfileLowerCLM
  exact LinearMap.mkContinuous_norm_le _ (by positivity) _

end AxialLift

section TubeJetOps

private def spatialJet0Equiv (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    F ≃ₗᵢ[ℝ] SpatialJet Cartesian F 0 :=
  (continuousMultilinearCurryFin0 ℝ Cartesian F).symm

/-- Wrap an `L`-periodic `CylinderHolder ν F` as a `TubeJetTuple L 0 ν F`. -/
def tube0OfCyl (L : ℝ) {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CylinderHolder ν F)
    (hfPer : ∀ x : ↥cylinderClosure, f (shiftCylinderClosure L x) = f x) :
    TubeJetTuple L 0 ν F :=
  ⟨fun j =>
      match j with
      | ⟨0, _⟩ => cylCompLeftCLM (spatialJet0Equiv F).toLinearIsometry.toContinuousLinearMap f,
    ⟨fun j => j.elim0, fun j x => by
      rcases j with ⟨j, hj⟩
      have hj0 : j = 0 := by omega
      subst hj0
      ext w
      change (spatialJet0Equiv F) (f (shiftCylinderClosure L x)) w = (spatialJet0Equiv F) (f x) w
      rw [hfPer x]⟩⟩

@[simp]
theorem tube0OfCyl_val (L : ℝ) {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : CylinderHolder ν F)
    (hfPer : ∀ x : ↥cylinderClosure, f (shiftCylinderClosure L x) = f x)
    (x : ↥cylinderClosure) :
    tubeVal (tube0OfCyl L f hfPer) x = f x := rfl

private def spatialJetCompMap {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : F →L[ℝ] G) (j : ℕ) :
    SpatialJet Cartesian F j →L[ℝ] SpatialJet Cartesian G j :=
  LinearMap.mkContinuous
    { toFun := fun m => φ.compContinuousMultilinearMap m
      map_add' := fun _ _ => by ext v; exact map_add φ _ _
      map_smul' := fun _ _ => by ext v; exact map_smul φ _ _ }
    ‖φ‖ fun m => by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
      exact (φ.le_opNorm (m v)).trans
        ((mul_le_mul_of_nonneg_left (m.le_opNorm v) (norm_nonneg φ)).trans_eq
          (mul_assoc _ _ _).symm)

/-- Post-composition by a continuous linear map on `TubeJetTuple L k ν`. -/
def tubeJetCompLeftCLM (L : ℝ) (k : ℕ) (ν : ℝ)
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : F →L[ℝ] G) :
    TubeJetTuple L k ν F →L[ℝ] TubeJetTuple L k ν G :=
  LinearMap.mkContinuous
    { toFun := fun u =>
        ⟨fun j => cylCompLeftCLM (spatialJetCompMap φ j.val) (u.1 j),
          ⟨fun j x hx => by
            have hD := u.2.1 j x hx
            have hEqFn : (cylCompLeftCLM (spatialJetCompMap φ j.castSucc.val)
                (u.1 j.castSucc)).toCartesian =
                spatialJetCompMap φ j.val ∘ (u.1 j.castSucc).toCartesian := by
              ext y w
              by_cases hy : y ∈ cylinderClosure <;>
                simp [CylinderHolder.toCartesian, hy, spatialJetCompMap]
            rw [hEqFn]
            refine ((spatialJetCompMap φ j.val).hasFDerivAt.comp x hD).congr_fderiv ?_
            ext dx w
            simp [spatialJetCompMap,
              CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)],
          fun j x => by simp [u.2.2 j x]⟩⟩
      map_add' := fun _ _ => by ext j x w; simp
      map_smul' := fun _ _ => by ext j x w; simp }
    (2 * ‖φ‖ + 1)
    (fun u => by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      change ‖cylCompLeftCLM (spatialJetCompMap φ j.val) (u.1 j)‖ ≤ _
      have h1 := (cylCompLeftCLM (σ := ν) (spatialJetCompMap φ j.val)).le_opNorm (u.1 j)
      have hCyl : ‖cylCompLeftCLM (σ := ν) (spatialJetCompMap φ j.val)‖ ≤
          2 * ‖spatialJetCompMap φ j.val‖ :=
        norm_cylCompLeftCLM_le (σ := ν) (spatialJetCompMap φ j.val)
      have hOp : ‖spatialJetCompMap φ j.val‖ ≤ ‖φ‖ :=
        LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _
      have h2 : ‖u.1 j‖ ≤ ‖u‖ := norm_le_pi_norm u.1 j
      calc ‖cylCompLeftCLM (spatialJetCompMap φ j.val) (u.1 j)‖
        _ ≤ 2 * ‖φ‖ * ‖u.1 j‖ := h1.trans (mul_le_mul_of_nonneg_right
            (hCyl.trans (mul_le_mul_of_nonneg_left hOp zero_le_two)) (norm_nonneg _))
        _ ≤ (2 * ‖φ‖ + 1) * ‖u‖ := by
            have hn : 0 ≤ ‖u‖ := norm_nonneg _
            nlinarith [norm_nonneg (u.1 j), norm_nonneg φ])

@[simp]
theorem tubeJetCompLeftCLM_val {L : ℝ} {k : ℕ} {ν : ℝ}
    {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : F →L[ℝ] G)
    (u : TubeJetTuple L k ν F) (x : ↥cylinderClosure) :
    tubeVal (tubeJetCompLeftCLM L k ν φ u) x = φ (tubeVal u x) := by
  change (cylCompLeftCLM (spatialJetCompMap φ 0) (u.1 ⟨0, Nat.zero_lt_succ k⟩)) x Fin.elim0 =
    φ (tubeVal u x)
  rw [cylCompLeftCLM_apply]
  rfl

private def jetBilin0 {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) :
    SpatialJet Cartesian A 0 →L[ℝ] SpatialJet Cartesian B 0 →L[ℝ] SpatialJet Cartesian C 0 :=
  let cA := (continuousMultilinearCurryFin0 ℝ Cartesian A).toLinearIsometry.toContinuousLinearMap
  let cB := (continuousMultilinearCurryFin0 ℝ Cartesian B).toLinearIsometry.toContinuousLinearMap
  let uC := (continuousMultilinearCurryFin0 ℝ Cartesian C).symm.toLinearIsometry.toContinuousLinearMap
  LinearMap.mkContinuous₂
    { toFun := fun a0 =>
        { toFun := fun b0 => uC (m (cA a0) (cB b0))
          map_add' := fun _ _ => by ext w; simp [cA, cB, uC]
          map_smul' := fun _ _ => by ext w; simp [cA, cB, uC] }
      map_add' := fun _ _ => by ext b0 w; simp [cA, cB, uC]
      map_smul' := fun _ _ => by ext b0 w; simp [cA, cB, uC] }
    ‖m‖
    (fun a0 b0 => by
      change ‖(continuousMultilinearCurryFin0 ℝ Cartesian C).symm (m (cA a0) (cB b0))‖ ≤
        ‖m‖ * ‖a0‖ * ‖b0‖
      rw [LinearIsometryEquiv.norm_map]
      exact (m.le_opNorm₂ (cA a0) (cB b0)).trans_eq (by
        change ‖m‖ * ‖(continuousMultilinearCurryFin0 ℝ Cartesian A) a0‖ *
            ‖(continuousMultilinearCurryFin0 ℝ Cartesian B) b0‖ = _
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]))

private def jetBilin1L {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) :
    SpatialJet Cartesian A 1 →L[ℝ] SpatialJet Cartesian B 0 →L[ℝ] SpatialJet Cartesian C 1 :=
  let cB := (continuousMultilinearCurryFin0 ℝ Cartesian B).toLinearIsometry.toContinuousLinearMap
  let c1A := (continuousMultilinearCurryFin1 ℝ Cartesian A).toLinearIsometry.toContinuousLinearMap
  let u1C := (continuousMultilinearCurryFin1 ℝ Cartesian C).symm.toLinearIsometry.toContinuousLinearMap
  LinearMap.mkContinuous₂
    { toFun := fun dA =>
        { toFun := fun b0 => u1C ((m.flip (cB b0)).comp (c1A dA))
          map_add' := fun _ _ => by ext w; simp [cB, c1A, u1C]
          map_smul' := fun _ _ => by ext w; simp [cB, c1A, u1C] }
      map_add' := fun _ _ => by ext b0 w; simp [cB, c1A, u1C]
      map_smul' := fun _ _ => by ext b0 w; simp [cB, c1A, u1C] }
    ‖m‖
    (fun dA b0 => by
      change ‖(continuousMultilinearCurryFin1 ℝ Cartesian C).symm
          ((m.flip (cB b0)).comp (c1A dA))‖ ≤ ‖m‖ * ‖dA‖ * ‖b0‖
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖m (c1A dA v) (cB b0)‖ ≤ ‖m‖ * ‖dA‖ * ‖b0‖ * ‖v‖
      calc ‖m (c1A dA v) (cB b0)‖
        _ ≤ ‖m‖ * ‖c1A dA v‖ * ‖cB b0‖ := m.le_opNorm₂ _ _
        _ ≤ ‖m‖ * (‖c1A dA‖ * ‖v‖) * ‖cB b0‖ := by gcongr; exact (c1A dA).le_opNorm v
        _ = ‖m‖ * ‖dA‖ * ‖b0‖ * ‖v‖ := by
            change ‖m‖ * (‖(continuousMultilinearCurryFin1 ℝ Cartesian A) dA‖ * ‖v‖) *
                ‖(continuousMultilinearCurryFin0 ℝ Cartesian B) b0‖ = _
            rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; ring)

private def jetBilin1R {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) :
    SpatialJet Cartesian A 0 →L[ℝ] SpatialJet Cartesian B 1 →L[ℝ] SpatialJet Cartesian C 1 :=
  let cA := (continuousMultilinearCurryFin0 ℝ Cartesian A).toLinearIsometry.toContinuousLinearMap
  let c1B := (continuousMultilinearCurryFin1 ℝ Cartesian B).toLinearIsometry.toContinuousLinearMap
  let u1C := (continuousMultilinearCurryFin1 ℝ Cartesian C).symm.toLinearIsometry.toContinuousLinearMap
  LinearMap.mkContinuous₂
    { toFun := fun a0 =>
        { toFun := fun dB => u1C ((m (cA a0)).comp (c1B dB))
          map_add' := fun _ _ => by ext w; simp [cA, c1B, u1C]
          map_smul' := fun _ _ => by ext w; simp [cA, c1B, u1C] }
      map_add' := fun _ _ => by ext dB w; simp [cA, c1B, u1C]
      map_smul' := fun _ _ => by ext dB w; simp [cA, c1B, u1C] }
    ‖m‖
    (fun a0 dB => by
      change ‖(continuousMultilinearCurryFin1 ℝ Cartesian C).symm
          ((m (cA a0)).comp (c1B dB))‖ ≤ ‖m‖ * ‖a0‖ * ‖dB‖
      rw [LinearIsometryEquiv.norm_map]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      change ‖m (cA a0) (c1B dB v)‖ ≤ ‖m‖ * ‖a0‖ * ‖dB‖ * ‖v‖
      calc ‖m (cA a0) (c1B dB v)‖
        _ ≤ ‖m‖ * ‖cA a0‖ * ‖c1B dB v‖ := m.le_opNorm₂ _ _
        _ ≤ ‖m‖ * ‖cA a0‖ * (‖c1B dB‖ * ‖v‖) := by gcongr; exact (c1B dB).le_opNorm v
        _ = ‖m‖ * ‖a0‖ * ‖dB‖ * ‖v‖ := by
            change ‖m‖ * ‖(continuousMultilinearCurryFin0 ℝ Cartesian A) a0‖ *
                (‖(continuousMultilinearCurryFin1 ℝ Cartesian B) dB‖ * ‖v‖) = _
            rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; ring)

private def cylBilinBound {σ : ℝ} {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    (x : CylinderHolder σ X) (y : CylinderHolder σ Y) : CylinderHolder σ Z :=
  have hCont : Continuous (fun p : ↥cylinderClosure => B (x p) (y p)) :=
    B.continuous₂.comp (x.continuous_toFun.prodMk y.continuous_toFun)
  have hSup : ∀ p : ↥cylinderClosure, ‖B (x p) (y p)‖ ≤ C * ‖x‖ * ‖y‖ := fun p =>
    (hB (x p) (y p)).trans (by
      gcongr
      · exact x.norm_apply_le p
      · exact y.norm_apply_le p)
  have hInc : ∀ p q : ↥cylinderClosure,
      ‖B (x p) (y p) - B (x q) (y q)‖ ≤ (2 * C * ‖x‖ * ‖y‖) * dist p.1 q.1 ^ σ := fun p q => by
    have hsplit : B (x p) (y p) - B (x q) (y q) =
        B (x p - x q) (y p) + B (x q) (y p - y q) := by
      rw [map_sub, sub_apply, map_sub]
      abel
    rw [hsplit]
    have h1 : ‖B (x p - x q) (y p)‖ ≤ C * (‖x‖ * dist p.1 q.1 ^ σ) * ‖y‖ :=
      (hB _ _).trans (by
        gcongr
        · exact x.norm_sub_le_holder p q
        · exact y.norm_apply_le p)
    have h2 : ‖B (x q) (y p - y q)‖ ≤ C * ‖x‖ * (‖y‖ * dist p.1 q.1 ^ σ) :=
      (hB _ _).trans (by
        gcongr
        · exact x.norm_apply_le q
        · exact y.norm_sub_le_holder p q)
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
  CylinderHolder.ofBounds hCont (C * ‖x‖ * ‖y‖) (2 * C * ‖x‖ * ‖y‖)
    (by positivity) (by positivity) hSup hInc

@[simp]
private theorem cylBilinBound_apply {σ : ℝ} {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    (x : CylinderHolder σ X) (y : CylinderHolder σ Y) (p : ↥cylinderClosure) :
    cylBilinBound B C hC hB x y p = B (x p) (y p) := rfl

private theorem norm_cylBilinBound_le {σ : ℝ} {X Y Z : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z]
    (B : X →L[ℝ] Y →L[ℝ] Z) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ x y, ‖B x y‖ ≤ C * ‖x‖ * ‖y‖)
    (x : CylinderHolder σ X) (y : CylinderHolder σ Y) :
    ‖cylBilinBound B C hC hB x y‖ ≤ 3 * C * ‖x‖ * ‖y‖ := by
  unfold cylBilinBound
  exact (CylinderHolder.norm_ofBounds_le _ _ _ (by positivity) (by positivity) _ _).trans_eq
    (by ring)

private theorem norm_jetBilin0_apply_le {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (a0 : SpatialJet Cartesian A 0) (b0 : SpatialJet Cartesian B 0) :
    ‖jetBilin0 m a0 b0‖ ≤ ‖m‖ * ‖a0‖ * ‖b0‖ := by
  change ‖(continuousMultilinearCurryFin0 ℝ Cartesian C).symm
      (m (continuousMultilinearCurryFin0 ℝ Cartesian A a0)
        (continuousMultilinearCurryFin0 ℝ Cartesian B b0))‖ ≤ ‖m‖ * ‖a0‖ * ‖b0‖
  rw [LinearIsometryEquiv.norm_map]
  exact (m.le_opNorm₂ _ _).trans_eq (by
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map])

private theorem norm_jetBilin1L_apply_le {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (dA : SpatialJet Cartesian A 1) (b0 : SpatialJet Cartesian B 0) :
    ‖jetBilin1L m dA b0‖ ≤ ‖m‖ * ‖dA‖ * ‖b0‖ := by
  change ‖(continuousMultilinearCurryFin1 ℝ Cartesian C).symm
      ((m.flip (continuousMultilinearCurryFin0 ℝ Cartesian B b0)).comp
        (continuousMultilinearCurryFin1 ℝ Cartesian A dA))‖ ≤ ‖m‖ * ‖dA‖ * ‖b0‖
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖m (continuousMultilinearCurryFin1 ℝ Cartesian A dA v)
      (continuousMultilinearCurryFin0 ℝ Cartesian B b0)‖ ≤ ‖m‖ * ‖dA‖ * ‖b0‖ * ‖v‖
  calc ‖m (continuousMultilinearCurryFin1 ℝ Cartesian A dA v)
        (continuousMultilinearCurryFin0 ℝ Cartesian B b0)‖
    _ ≤ ‖m‖ * ‖continuousMultilinearCurryFin1 ℝ Cartesian A dA v‖ *
        ‖continuousMultilinearCurryFin0 ℝ Cartesian B b0‖ := m.le_opNorm₂ _ _
    _ ≤ ‖m‖ * (‖continuousMultilinearCurryFin1 ℝ Cartesian A dA‖ * ‖v‖) *
        ‖continuousMultilinearCurryFin0 ℝ Cartesian B b0‖ := by
        gcongr; exact (continuousMultilinearCurryFin1 ℝ Cartesian A dA).le_opNorm v
    _ = ‖m‖ * ‖dA‖ * ‖b0‖ * ‖v‖ := by
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; ring

private theorem norm_jetBilin1R_apply_le {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (a0 : SpatialJet Cartesian A 0) (dB : SpatialJet Cartesian B 1) :
    ‖jetBilin1R m a0 dB‖ ≤ ‖m‖ * ‖a0‖ * ‖dB‖ := by
  change ‖(continuousMultilinearCurryFin1 ℝ Cartesian C).symm
      ((m (continuousMultilinearCurryFin0 ℝ Cartesian A a0)).comp
        (continuousMultilinearCurryFin1 ℝ Cartesian B dB))‖ ≤ ‖m‖ * ‖a0‖ * ‖dB‖
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  change ‖m (continuousMultilinearCurryFin0 ℝ Cartesian A a0)
      (continuousMultilinearCurryFin1 ℝ Cartesian B dB v)‖ ≤ ‖m‖ * ‖a0‖ * ‖dB‖ * ‖v‖
  calc ‖m (continuousMultilinearCurryFin0 ℝ Cartesian A a0)
        (continuousMultilinearCurryFin1 ℝ Cartesian B dB v)‖
    _ ≤ ‖m‖ * ‖continuousMultilinearCurryFin0 ℝ Cartesian A a0‖ *
        ‖continuousMultilinearCurryFin1 ℝ Cartesian B dB v‖ := m.le_opNorm₂ _ _
    _ ≤ ‖m‖ * ‖continuousMultilinearCurryFin0 ℝ Cartesian A a0‖ *
        (‖continuousMultilinearCurryFin1 ℝ Cartesian B dB‖ * ‖v‖) := by
        gcongr; exact (continuousMultilinearCurryFin1 ℝ Cartesian B dB).le_opNorm v
    _ = ‖m‖ * ‖a0‖ * ‖dB‖ * ‖v‖ := by
        rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]; ring

private def jetBilin1Arr {L ν : ℝ}
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    (j : Fin 2) → CylinderHolder ν (SpatialJet Cartesian C j)
  | ⟨0, _⟩ => cylBilinBound (jetBilin0 m) ‖m‖ (norm_nonneg m)
      (norm_jetBilin0_apply_le m) (a.1 0) (b.1 0)
  | ⟨1, _⟩ => cylBilinBound (jetBilin1L m) ‖m‖ (norm_nonneg m)
        (norm_jetBilin1L_apply_le m) (a.1 1) (b.1 0) +
      cylBilinBound (jetBilin1R m) ‖m‖ (norm_nonneg m)
        (norm_jetBilin1R_apply_le m) (a.1 0) (b.1 1)

private theorem jetBilin1Arr_mem {L ν : ℝ}
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    jetBilin1Arr m a b ∈ tubeJetSubmodule L 1 ν C := by
  let c0A := (continuousMultilinearCurryFin0 ℝ Cartesian A).toLinearIsometry.toContinuousLinearMap
  let c0B := (continuousMultilinearCurryFin0 ℝ Cartesian B).toLinearIsometry.toContinuousLinearMap
  let u0C := (continuousMultilinearCurryFin0 ℝ Cartesian C).symm.toLinearIsometry.toContinuousLinearMap
  let c1A := (continuousMultilinearCurryFin1 ℝ Cartesian A).toLinearIsometry.toContinuousLinearMap
  let c1B := (continuousMultilinearCurryFin1 ℝ Cartesian B).toLinearIsometry.toContinuousLinearMap
  refine ⟨fun j x hx => ?_, fun j x => ?_⟩
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hDa := a.2.1 0 x hx
    have hDb := b.2.1 0 x hx
    let fA := fun y => c0A ((a.1 0).toCartesian y)
    let fB := fun y => c0B ((b.1 0).toCartesian y)
    have hDa' : HasFDerivAt fA (c1A ((a.1 1).toCartesian x)) x := by
      have hd := c0A.hasFDerivAt.comp x hDa
      refine hd.congr_fderiv ?_
      ext v
      change (continuousMultilinearCurryFin0 ℝ Cartesian A)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) A
            ((a.1 1).toCartesian x) v) =
        (continuousMultilinearCurryFin1 ℝ Cartesian A) ((a.1 1).toCartesian x) v
      rw [continuousMultilinearCurryFin0_apply, continuousMultilinearCurryLeftEquiv_apply,
        continuousMultilinearCurryFin1_apply]
      congr 1; ext i; fin_cases i; rfl
    have hDb' : HasFDerivAt fB (c1B ((b.1 1).toCartesian x)) x := by
      have hd := c0B.hasFDerivAt.comp x hDb
      refine hd.congr_fderiv ?_
      ext v
      change (continuousMultilinearCurryFin0 ℝ Cartesian B)
          (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 1 => Cartesian) B
            ((b.1 1).toCartesian x) v) =
        (continuousMultilinearCurryFin1 ℝ Cartesian B) ((b.1 1).toCartesian x) v
      rw [continuousMultilinearCurryFin0_apply, continuousMultilinearCurryLeftEquiv_apply,
        continuousMultilinearCurryFin1_apply]
      congr 1; ext i; fin_cases i; rfl
    have hProd := u0C.hasFDerivAt.comp x
      ((m.isBoundedBilinearMap.hasFDerivAt (fA x, fB x)).comp x (hDa'.prodMk hDb'))
    have hEq : (jetBilin1Arr m a b 0).toCartesian =ᶠ[𝓝 x] fun y => u0C (m (fA y) (fB y)) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
      have hyc := subset_cylinderClosure_of_mem_tube hy
      ext w
      rw [CylinderHolder.toCartesian_apply_mem _ hyc]
      change (cylBilinBound (jetBilin0 m) ‖m‖ (norm_nonneg m)
          (norm_jetBilin0_apply_le m) (a.1 0) (b.1 0) ⟨y, hyc⟩) w = (u0C (m (fA y) (fB y))) w
      rw [cylBilinBound_apply]
      change (u0C (m (c0A (a.1 0 ⟨y, hyc⟩)) (c0B (b.1 0 ⟨y, hyc⟩)))) w = _
      simp only [fA, fB, CylinderHolder.toCartesian_apply_mem _ hyc]
    refine (hProd.congr_of_eventuallyEq hEq).congr_fderiv ?_
    ext v w
    have hxc := subset_cylinderClosure_of_mem_tube hx
    change (u0C (m (fA x) (c1B ((b.1 1).toCartesian x) v) +
        m (c1A ((a.1 1).toCartesian x) v) (fB x))) w =
      ((jetBilin1Arr m a b 1).toCartesian x) (Fin.cons v w)
    rw [CylinderHolder.toCartesian_apply_mem (jetBilin1Arr m a b 1) hxc,
      CylinderHolder.toCartesian_apply_mem (a.1 1) hxc,
      CylinderHolder.toCartesian_apply_mem (b.1 1) hxc]
    change m (fA x) (c1B (b.1 1 ⟨x, hxc⟩) v) + m (c1A (a.1 1 ⟨x, hxc⟩) v) (fB x) =
      (cylBilinBound (jetBilin1L m) ‖m‖ (norm_nonneg m) (norm_jetBilin1L_apply_le m)
          (a.1 1) (b.1 0) ⟨x, hxc⟩ +
        cylBilinBound (jetBilin1R m) ‖m‖ (norm_nonneg m) (norm_jetBilin1R_apply_le m)
          (a.1 0) (b.1 1) ⟨x, hxc⟩) (Fin.cons v w)
    rw [add_apply, cylBilinBound_apply, cylBilinBound_apply]
    change m (fA x) (c1B (b.1 1 ⟨x, hxc⟩) v) + m (c1A (a.1 1 ⟨x, hxc⟩) v) (fB x) =
      (continuousMultilinearCurryFin1 ℝ Cartesian C).symm
          ((m.flip (continuousMultilinearCurryFin0 ℝ Cartesian B (b.1 0 ⟨x, hxc⟩))).comp
            (c1A (a.1 1 ⟨x, hxc⟩))) (Fin.cons v w) +
        (continuousMultilinearCurryFin1 ℝ Cartesian C).symm
          ((m (continuousMultilinearCurryFin0 ℝ Cartesian A (a.1 0 ⟨x, hxc⟩))).comp
            (c1B (b.1 1 ⟨x, hxc⟩))) (Fin.cons v w)
    rw [continuousMultilinearCurryFin1_symm_apply, continuousMultilinearCurryFin1_symm_apply]
    simp only [Fin.cons_zero, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
      fA, fB, CylinderHolder.toCartesian_apply_mem _ hxc,
      continuousMultilinearCurryFin0_apply]
    rw [add_comm]
    rfl
  · fin_cases j
    · change cylBilinBound (jetBilin0 m) ‖m‖ (norm_nonneg m) (norm_jetBilin0_apply_le m)
          (a.1 0) (b.1 0) (shiftCylinderClosure L x) =
        cylBilinBound (jetBilin0 m) ‖m‖ (norm_nonneg m) (norm_jetBilin0_apply_le m)
          (a.1 0) (b.1 0) x
      rw [cylBilinBound_apply, cylBilinBound_apply, a.2.2 0 x, b.2.2 0 x]
    · change (cylBilinBound (jetBilin1L m) ‖m‖ (norm_nonneg m) (norm_jetBilin1L_apply_le m)
            (a.1 1) (b.1 0) (shiftCylinderClosure L x) +
          cylBilinBound (jetBilin1R m) ‖m‖ (norm_nonneg m) (norm_jetBilin1R_apply_le m)
            (a.1 0) (b.1 1) (shiftCylinderClosure L x)) =
        (cylBilinBound (jetBilin1L m) ‖m‖ (norm_nonneg m) (norm_jetBilin1L_apply_le m)
            (a.1 1) (b.1 0) x +
          cylBilinBound (jetBilin1R m) ‖m‖ (norm_nonneg m) (norm_jetBilin1R_apply_le m)
            (a.1 0) (b.1 1) x)
      rw [cylBilinBound_apply, cylBilinBound_apply, cylBilinBound_apply, cylBilinBound_apply,
        a.2.2 0 x, a.2.2 1 x, b.2.2 0 x, b.2.2 1 x]

private def tubeJet1BilinVal {L ν : ℝ}
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) : TubeJetTuple L 1 ν C :=
  ⟨jetBilin1Arr m a b, jetBilin1Arr_mem m a b⟩

private theorem tubeJet1BilinVal_add_right {L ν : ℝ}
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (a : TubeJetTuple L 1 ν A) (b₁ b₂ : TubeJetTuple L 1 ν B) :
    tubeJet1BilinVal m a (b₁ + b₂) = tubeJet1BilinVal m a b₁ + tubeJet1BilinVal m a b₂ := by
  ext j x w
  fin_cases j
  · change jetBilin0 m (a.1 0 x) ((b₁.1 0 + b₂.1 0) x) w =
      (jetBilin0 m (a.1 0 x) (b₁.1 0 x) + jetBilin0 m (a.1 0 x) (b₂.1 0 x)) w
    rw [CylinderHolder.coe_add, Pi.add_apply, map_add]
  · change (jetBilin1L m (a.1 1 x) ((b₁.1 0 + b₂.1 0) x) +
        jetBilin1R m (a.1 0 x) ((b₁.1 1 + b₂.1 1) x)) w =
      ((jetBilin1L m (a.1 1 x) (b₁.1 0 x) + jetBilin1R m (a.1 0 x) (b₁.1 1 x)) +
        (jetBilin1L m (a.1 1 x) (b₂.1 0 x) + jetBilin1R m (a.1 0 x) (b₂.1 1 x))) w
    simp only [CylinderHolder.coe_add, Pi.add_apply, map_add, add_apply]
    abel

private theorem tubeJet1BilinVal_smul_right {L ν : ℝ}
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (a : TubeJetTuple L 1 ν A) (r : ℝ) (b : TubeJetTuple L 1 ν B) :
    tubeJet1BilinVal m a (r • b) = r • tubeJet1BilinVal m a b := by
  ext j x w
  fin_cases j
  · change jetBilin0 m (a.1 0 x) ((r • b.1 0) x) w = (r • jetBilin0 m (a.1 0 x) (b.1 0 x)) w
    rw [CylinderHolder.coe_smul, Pi.smul_apply, map_smul]
  · change (jetBilin1L m (a.1 1 x) ((r • b.1 0) x) +
        jetBilin1R m (a.1 0 x) ((r • b.1 1) x)) w =
      (r • (jetBilin1L m (a.1 1 x) (b.1 0 x) + jetBilin1R m (a.1 0 x) (b.1 1 x))) w
    simp only [CylinderHolder.coe_smul, Pi.smul_apply, map_smul, smul_add]

private theorem tubeJet1BilinVal_add_left {L ν : ℝ}
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (a₁ a₂ : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    tubeJet1BilinVal m (a₁ + a₂) b = tubeJet1BilinVal m a₁ b + tubeJet1BilinVal m a₂ b := by
  ext j x w
  fin_cases j
  · change jetBilin0 m ((a₁.1 0 + a₂.1 0) x) (b.1 0 x) w =
      (jetBilin0 m (a₁.1 0 x) (b.1 0 x) + jetBilin0 m (a₂.1 0 x) (b.1 0 x)) w
    rw [CylinderHolder.coe_add, Pi.add_apply, map_add, add_apply]
  · change (jetBilin1L m ((a₁.1 1 + a₂.1 1) x) (b.1 0 x) +
        jetBilin1R m ((a₁.1 0 + a₂.1 0) x) (b.1 1 x)) w =
      ((jetBilin1L m (a₁.1 1 x) (b.1 0 x) + jetBilin1R m (a₁.1 0 x) (b.1 1 x)) +
        (jetBilin1L m (a₂.1 1 x) (b.1 0 x) + jetBilin1R m (a₂.1 0 x) (b.1 1 x))) w
    simp only [CylinderHolder.coe_add, Pi.add_apply, map_add, add_apply]
    abel

private theorem tubeJet1BilinVal_smul_left {L ν : ℝ}
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (r : ℝ) (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    tubeJet1BilinVal m (r • a) b = r • tubeJet1BilinVal m a b := by
  ext j x w
  fin_cases j
  · change jetBilin0 m ((r • a.1 0) x) (b.1 0 x) w = (r • jetBilin0 m (a.1 0 x) (b.1 0 x)) w
    rw [CylinderHolder.coe_smul, Pi.smul_apply, map_smul, smul_apply]
  · change (jetBilin1L m ((r • a.1 1) x) (b.1 0 x) +
        jetBilin1R m ((r • a.1 0) x) (b.1 1 x)) w =
      (r • (jetBilin1L m (a.1 1 x) (b.1 0 x) + jetBilin1R m (a.1 0 x) (b.1 1 x))) w
    simp only [CylinderHolder.coe_smul, Pi.smul_apply, map_smul, smul_apply, smul_add]

private theorem norm_tubeJet1BilinVal_le {L ν : ℝ}
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    ‖tubeJet1BilinVal m a b‖ ≤ (6 * ‖m‖ + 1) * ‖a‖ * ‖b‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  have ha0 : ‖a.1 0‖ ≤ ‖a‖ := norm_le_pi_norm a.1 0
  have ha1 : ‖a.1 1‖ ≤ ‖a‖ := norm_le_pi_norm a.1 1
  have hb0 : ‖b.1 0‖ ≤ ‖b‖ := norm_le_pi_norm b.1 0
  have hb1 : ‖b.1 1‖ ≤ ‖b‖ := norm_le_pi_norm b.1 1
  fin_cases j
  · have hc := norm_cylBilinBound_le (σ := ν) (jetBilin0 m) ‖m‖ (norm_nonneg m)
      (norm_jetBilin0_apply_le m) (a.1 0) (b.1 0)
    have h1 : 3 * ‖m‖ * ‖a.1 0‖ * ‖b.1 0‖ ≤ 3 * ‖m‖ * ‖a‖ * ‖b‖ := by gcongr
    have h2 : 3 * ‖m‖ * ‖a‖ * ‖b‖ ≤ (6 * ‖m‖ + 1) * ‖a‖ * ‖b‖ := by
      gcongr; linarith [norm_nonneg m]
    exact hc.trans (h1.trans h2)
  · have hc1 := norm_cylBilinBound_le (σ := ν) (jetBilin1L m) ‖m‖ (norm_nonneg m)
      (norm_jetBilin1L_apply_le m) (a.1 1) (b.1 0)
    have hc2 := norm_cylBilinBound_le (σ := ν) (jetBilin1R m) ‖m‖ (norm_nonneg m)
      (norm_jetBilin1R_apply_le m) (a.1 0) (b.1 1)
    have hsum := (norm_add_le _ _).trans (add_le_add hc1 hc2)
    have h1 : 3 * ‖m‖ * ‖a.1 1‖ * ‖b.1 0‖ + 3 * ‖m‖ * ‖a.1 0‖ * ‖b.1 1‖ ≤
        6 * ‖m‖ * ‖a‖ * ‖b‖ := by
      have ha : 3 * ‖m‖ * ‖a.1 1‖ * ‖b.1 0‖ ≤ 3 * ‖m‖ * ‖a‖ * ‖b‖ := by gcongr
      have hb : 3 * ‖m‖ * ‖a.1 0‖ * ‖b.1 1‖ ≤ 3 * ‖m‖ * ‖a‖ * ‖b‖ := by gcongr
      linarith
    have h2 : 6 * ‖m‖ * ‖a‖ * ‖b‖ ≤ (6 * ‖m‖ + 1) * ‖a‖ * ‖b‖ := by
      gcongr; linarith [norm_nonneg m]
    exact hsum.trans (h1.trans h2)

/-- Bilinear pointwise multiplication on `TubeJetTuple L 1 ν` via the Leibniz rule. -/
def tubeJet1BilinCLM (L : ℝ) (ν : ℝ)
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) :
    TubeJetTuple L 1 ν A →L[ℝ] TubeJetTuple L 1 ν B →L[ℝ] TubeJetTuple L 1 ν C :=
  LinearMap.mkContinuous₂
    { toFun := fun a =>
        { toFun := tubeJet1BilinVal m a
          map_add' := tubeJet1BilinVal_add_right m a
          map_smul' := tubeJet1BilinVal_smul_right m a }
      map_add' := fun a₁ a₂ => LinearMap.ext fun b => tubeJet1BilinVal_add_left m a₁ a₂ b
      map_smul' := fun r a => LinearMap.ext fun b => tubeJet1BilinVal_smul_left m r a b }
    (6 * ‖m‖ + 1)
    (norm_tubeJet1BilinVal_le m)

@[simp]
theorem tubeJet1BilinCLM_val {L ν : ℝ}
    {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B)
    (x : ↥cylinderClosure) :
    tubeVal (tubeJet1BilinCLM L ν m a b) x = m (tubeVal a x) (tubeVal b x) := by
  change continuousMultilinearCurryFin0 ℝ Cartesian C
      (cylBilinBound (jetBilin0 m) ‖m‖ (norm_nonneg m) (norm_jetBilin0_apply_le m)
        (a.1 0) (b.1 0) x) =
    m (tubeVal a x) (tubeVal b x)
  rw [cylBilinBound_apply]
  unfold jetBilin0
  simp [tubeVal]
  rw [show (![] : Fin 0 → Cartesian) = Fin.elim0 from Subsingleton.elim _ _]

end TubeJetOps

section AxialDerivAndLift1

/-- First axial derivative `HolderProfile L 1 ν →L[ℝ] HolderProfile L 0 ν`. -/
def holderDeriv0CLM {L : ℝ} (_hL : 0 < L) {ν : ℝ} (_hν₀ : 0 ≤ ν) (_hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →L[ℝ] HolderProfile L 0 ν :=
  let mkDeriv (f : HolderProfile L 1 ν) : AddCircle L → ℝ :=
    profileOfPeriodic (circleJet L 1 f.val) (circleJet_periodic L 1 f.val)
  let hLift (f : HolderProfile L 1 ν) : liftCircle L (mkDeriv f) = deriv (liftCircle L f) := by
    rw [liftCircle_profileOfPeriodic, circleJet, iteratedDeriv_one]
  let hcj (f : HolderProfile L 1 ν) (z : ℝ) :
      circleJet L 0 (mkDeriv f) z = circleJet L 1 f.val z := by
    simp only [circleJet, iteratedDeriv_zero, iteratedDeriv_one, hLift f]
  let hMem (f : HolderProfile L 1 ν) :
      ContDiff ℝ (0 : ℕ) (liftCircle L (mkDeriv f)) ∧ holderEDist L 0 ν (mkDeriv f) 0 ≠ ⊤ := by
    refine ⟨?_, ?_⟩
    · rw [hLift f]
      have hf : ContDiff ℝ ((0 : ℕ∞ω) + 1) (liftCircle L f.val) := by
        simpa using f.property.1
      exact hf.deriv'
    · have hjet : holderJetEDist L 0 (mkDeriv f) 0 ≤ holderJetEDist L 1 f.val 0 := by
        unfold holderJetEDist
        change (∑ j ∈ Finset.range 1, ⨆ z, edist (circleJet L j (mkDeriv f) z) (circleJet L j 0 z)) ≤
          ∑ j ∈ Finset.range 2, ⨆ z, edist (circleJet L j f.val z) (circleJet L j 0 z)
        simp only [circleJet_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
        simp only [hcj f]
        exact le_add_self
      have hinc : holderIncrementEDist L 0 ν (mkDeriv f) 0 ≤ holderIncrementEDist L 1 ν f.val 0 := by
        unfold holderIncrementEDist
        refine le_of_eq ?_
        congr 1; funext x; congr 1; funext y
        split_ifs
        · rfl
        · congr 1
          change edist (circleJet L 0 (mkDeriv f) x - circleJet L 0 (mkDeriv f) y)
              (circleJet L 0 0 x - circleJet L 0 0 y) =
            edist (circleJet L 1 f.val x - circleJet L 1 f.val y)
              (circleJet L 1 0 x - circleJet L 1 0 y)
          simp only [circleJet_zero]
          rw [hcj f x, hcj f y]
      exact ne_top_of_le_ne_top f.property.2 (add_le_add hjet hinc)
  LinearMap.mkContinuous
    { toFun := fun f => ⟨mkDeriv f, hMem f⟩
      map_add' := fun f g => by
        apply Subtype.ext; funext q
        refine Quotient.inductionOn q fun z => ?_
        change circleJet L 1 (f.val + g.val) z = circleJet L 1 f.val z + circleJet L 1 g.val z
        exact circleJet_add f.property.1 g.property.1 (by omega) z
      map_smul' := fun c f => by
        apply Subtype.ext; funext q
        refine Quotient.inductionOn q fun z => ?_
        change circleJet L 1 (c • f.val) z = c • circleJet L 1 f.val z
        exact circleJet_smul c f.property.1 (by omega) z }
    2
    (fun f => by
      refine (holderProfile_norm_le_of_bounds (M := fun _ => ‖f‖) (H := ‖f‖)
        (fun _ _ => norm_nonneg f) (norm_nonneg f) (fun j hj z => ?_) (fun x y => ?_)).trans_eq
        (by simp; ring)
      · have hj0 : j = 0 := Nat.le_zero.mp hj
        subst hj0
        change |circleJet L 0 (mkDeriv f) z| ≤ ‖f‖
        rw [hcj f z]
        exact abs_circleJet_le_norm f le_rfl z
      · change |circleJet L 0 (mkDeriv f) x - circleJet L 0 (mkDeriv f) y| ≤
          ‖f‖ * dist (x : AddCircle L) (y : AddCircle L) ^ ν
        simp only [hcj f]
        exact abs_circleJet_sub_le_norm f x y)

@[simp]
theorem liftCircle_holderDeriv0CLM {L : ℝ} (hL : 0 < L) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (f : HolderProfile L 1 ν) (z : ℝ) :
    liftCircle L (holderDeriv0CLM hL hν₀ hν₁ f) z = deriv (liftCircle L f) z := by
  change liftCircle L (profileOfPeriodic (circleJet L 1 f.val) (circleJet_periodic L 1 f.val)) z =
    deriv (liftCircle L f) z
  rw [liftCircle_profileOfPeriodic, circleJet, iteratedDeriv_one]

private theorem norm_holderDeriv0CLM_apply_le {L : ℝ} (hL : 0 < L) {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (f : HolderProfile L 1 ν) :
    ‖holderDeriv0CLM hL hν₀ hν₁ f‖ ≤ 2 * ‖f‖ := by
  have hcj : ∀ z, circleJet L 0 ((holderDeriv0CLM hL hν₀ hν₁ f).val) z = circleJet L 1 f.val z :=
    fun z => by
      simp only [circleJet, iteratedDeriv_zero, liftCircle_holderDeriv0CLM, iteratedDeriv_one]
  refine holderProfile_norm_le_of_bounds (M := fun _ => ‖f‖) (H := ‖f‖)
    (fun _ _ => norm_nonneg f) (norm_nonneg f) (fun j hj z => ?_) (fun x y => ?_) |>.trans_eq
    (by simp; ring)
  · have hj0 : j = 0 := Nat.le_zero.mp hj
    subst hj0
    rw [hcj z]
    exact abs_circleJet_le_norm f le_rfl z
  · simp only [hcj]
    exact abs_circleJet_sub_le_norm f x y

private def axialLift1Arr (L : ℝ) (hL : 0 < L) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (f : HolderProfile L 1 ν) :
    (j : Fin 2) → CylinderHolder ν (SpatialJet Cartesian ℝ j)
  | ⟨0, _⟩ => cylCompLeftCLM (spatialJet0Equiv ℝ).toLinearIsometry.toContinuousLinearMap
      (axialLiftCyl0CLM L hν₀ (holderProfileLowerCLM hL 0 hν₀ hν₁ f))
  | ⟨1, _⟩ =>
      let φ : ℝ →L[ℝ] SpatialJet Cartesian ℝ 1 :=
        (continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm.toLinearIsometry.toContinuousLinearMap.comp
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
            (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)))
      cylCompLeftCLM φ (axialLiftCyl0CLM L hν₀ (holderDeriv0CLM hL hν₀ hν₁ f))

private theorem axialLift1Arr_mem (L : ℝ) (hL : 0 < L) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (f : HolderProfile L 1 ν) :
    axialLift1Arr L hL hν₀ hν₁ f ∈ tubeJetSubmodule L 1 ν ℝ := by
  refine ⟨fun j x hx => ?_, fun j x => ?_⟩
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hDf : HasDerivAt (liftCircle L f.val) (deriv (liftCircle L f.val) (x 2)) (x 2) :=
      ((f.property.1.differentiable one_ne_zero) (x 2)).hasDerivAt
    have hComp := hDf.hasFDerivAt.comp x
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).hasFDerivAt
    have hLift := (spatialJet0Equiv ℝ).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x hComp
    have hEq : (axialLift1Arr L hL hν₀ hν₁ f 0).toCartesian =ᶠ[𝓝 x]
        fun y => spatialJet0Equiv ℝ (liftCircle L f.val (y 2)) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
      have hyc := subset_cylinderClosure_of_mem_tube hy
      rw [CylinderHolder.toCartesian_apply_mem _ hyc]
      rfl
    refine (hLift.congr_of_eventuallyEq hEq).congr_fderiv ?_
    ext v w
    have hxc := subset_cylinderClosure_of_mem_tube hx
    rw [continuousMultilinearCurryLeftEquiv_apply, CylinderHolder.toCartesian_apply_mem _ hxc]
    dsimp [axialLift1Arr]
    rw [cylCompLeftCLM_apply]
    have hLiftD : (holderDeriv0CLM hL hν₀ hν₁ f) (x 2 : AddCircle L) =
        deriv (liftCircle L f.val) (x 2) :=
      liftCircle_holderDeriv0CLM hL hν₀ hν₁ f (x 2)
    change v 2 * deriv (liftCircle L f.val) (x 2) =
      (holderDeriv0CLM hL hν₀ hν₁ f) (x 2 : AddCircle L) * v 2
    rw [hLiftD, mul_comm]
  · fin_cases j
    · ext w
      change liftCircle L (holderProfileLowerCLM hL 0 hν₀ hν₁ f) (x.1 2 + L) =
        liftCircle L (holderProfileLowerCLM hL 0 hν₀ hν₁ f) (x.1 2)
      exact liftCircle_periodic _ (x.1 2)
    · ext w
      change (axialLift1Arr L hL hν₀ hν₁ f 1 (shiftCylinderClosure L x)) w =
        (axialLift1Arr L hL hν₀ hν₁ f 1 x) w
      have hper : axialLiftCyl0CLM L hν₀ (holderDeriv0CLM hL hν₀ hν₁ f)
          (shiftCylinderClosure L x) =
          axialLiftCyl0CLM L hν₀ (holderDeriv0CLM hL hν₀ hν₁ f) x := by
        change liftCircle L (holderDeriv0CLM hL hν₀ hν₁ f) (x.1 2 + L) =
          liftCircle L (holderDeriv0CLM hL hν₀ hν₁ f) (x.1 2)
        exact liftCircle_periodic _ (x.1 2)
      simp only [axialLift1Arr, cylCompLeftCLM_apply, hper]

/-- Lift `HolderProfile L 1 ν` into `TubeJetTuple L 1 ν ℝ` along `x ↦ x 2`. -/
def axialLiftTubeJet1CLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →L[ℝ] TubeJetTuple L 1 ν ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => ⟨axialLift1Arr L Fact.out hν₀ hν₁ f,
        axialLift1Arr_mem L Fact.out hν₀ hν₁ f⟩
      map_add' := fun f g => by
        ext j x w
        fin_cases j
        · change liftCircle L f.val (x.1 2) + liftCircle L g.val (x.1 2) =
            liftCircle L f.val (x.1 2) + liftCircle L g.val (x.1 2)
          rfl
        · change (axialLift1Arr L Fact.out hν₀ hν₁ (f + g) 1 x) w =
            (axialLift1Arr L Fact.out hν₀ hν₁ f 1 x + axialLift1Arr L Fact.out hν₀ hν₁ g 1 x) w
          simp only [axialLift1Arr, map_add, CylinderHolder.coe_add, Pi.add_apply]
      map_smul' := fun c f => by
        ext j x w
        fin_cases j
        · change c * liftCircle L f.val (x.1 2) = c * liftCircle L f.val (x.1 2)
          rfl
        · change (axialLift1Arr L Fact.out hν₀ hν₁ (c • f) 1 x) w =
            (c • axialLift1Arr L Fact.out hν₀ hν₁ f 1 x) w
          simp only [axialLift1Arr, map_smul, CylinderHolder.coe_smul, Pi.smul_apply] }
    16
    (fun f => by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
      fin_cases j
      · have h1 := norm_cylCompLeftCLM_le (σ := ν)
          (spatialJet0Equiv ℝ).toLinearIsometry.toContinuousLinearMap
        have hIso : ‖(spatialJet0Equiv ℝ).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
          ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
            rw [one_mul]; change ‖spatialJet0Equiv ℝ x‖ ≤ ‖x‖
            rw [LinearIsometryEquiv.norm_map]
        have hL0 := (cylCompLeftCLM (σ := ν)
          (spatialJet0Equiv ℝ).toLinearIsometry.toContinuousLinearMap).le_opNorm
          (axialLiftCyl0CLM L hν₀ (holderProfileLowerCLM Fact.out 0 hν₀ hν₁ f))
        have hA := (axialLiftCyl0CLM L hν₀).le_opNorm (holderProfileLowerCLM Fact.out 0 hν₀ hν₁ f)
        have hAx : ‖axialLiftCyl0CLM L hν₀‖ ≤ 2 := norm_axialLiftCyl0CLM_le hν₀
        have hLow := (holderProfileLowerCLM (L := L) Fact.out 0 hν₀ hν₁).le_opNorm f
        have hLowN : ‖holderProfileLowerCLM (L := L) Fact.out 0 hν₀ hν₁‖ ≤ 3 := by
          simpa using norm_holderProfileLowerCLM_le (L := L) Fact.out 0 hν₀ hν₁
        calc ‖axialLift1Arr L Fact.out hν₀ hν₁ f 0‖
          _ ≤ 2 * 1 * (2 * (3 * ‖f‖)) := hL0.trans (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hIso zero_le_two))
              (hA.trans (mul_le_mul hAx (hLow.trans (mul_le_mul_of_nonneg_right hLowN (norm_nonneg f)))
                (norm_nonneg _) zero_le_two)) (norm_nonneg _) (by norm_num))
          _ ≤ 16 * ‖f‖ := by nlinarith [norm_nonneg f]
      · let φ : ℝ →L[ℝ] SpatialJet Cartesian ℝ 1 :=
          (continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm.toLinearIsometry.toContinuousLinearMap.comp
            (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
              (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)))
        have hφ : ‖φ‖ ≤ 1 := by
          refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => ?_
          rw [one_mul]; change ‖(continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm _‖ ≤ ‖r‖
          rw [LinearIsometryEquiv.norm_map]
          refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg r) fun v => ?_
          change |((1 : ℝ →L[ℝ] ℝ) r) * (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 v)| ≤ ‖r‖ * ‖v‖
          rw [one_apply_eq_self, abs_mul]
          exact mul_le_mul_of_nonneg_left (by
            simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (2 : Fin 3)) (norm_nonneg r)
        have h1 := norm_cylCompLeftCLM_le (σ := ν) φ
        have hL1 := (cylCompLeftCLM (σ := ν) φ).le_opNorm
          (axialLiftCyl0CLM L hν₀ (holderDeriv0CLM Fact.out hν₀ hν₁ f))
        have hA := (axialLiftCyl0CLM L hν₀).le_opNorm (holderDeriv0CLM Fact.out hν₀ hν₁ f)
        have hAx : ‖axialLiftCyl0CLM L hν₀‖ ≤ 2 := norm_axialLiftCyl0CLM_le hν₀
        have hD := norm_holderDeriv0CLM_apply_le Fact.out hν₀ hν₁ f
        calc ‖axialLift1Arr L Fact.out hν₀ hν₁ f 1‖
          _ ≤ 2 * 1 * (2 * (2 * ‖f‖)) := hL1.trans (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hφ zero_le_two))
              (hA.trans (mul_le_mul hAx hD (norm_nonneg _) zero_le_two)) (norm_nonneg _) (by norm_num))
          _ ≤ 16 * ‖f‖ := by nlinarith [norm_nonneg f])

@[simp]
theorem axialLiftTubeJet1CLM_val {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (f : HolderProfile L 1 ν) (x : ↥cylinderClosure) :
    tubeVal (axialLiftTubeJet1CLM L hν₀ hν₁ f) x = f (x.1 2 : AddCircle L) := by
  dsimp [axialLiftTubeJet1CLM, axialLift1Arr, tubeVal]
  rw [cylCompLeftCLM_apply]
  rfl

end AxialDerivAndLift1

section O2DerivativeEquivariance

/-- Planar rotation about the z-axis as a continuous linear map on `Cartesian`. -/
def rotCLM (θ : ℝ) : Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    { toFun := rotateCartesian θ
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [rotateCartesian] <;> ring
      map_smul' := fun r x => by
        ext i; fin_cases i <;> simp [rotateCartesian] <;> ring }
    1
    (fun x => by
      rw [one_mul]
      change ‖rotateCartesian θ x‖ ≤ ‖x‖
      exact le_of_eq (by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [rotateCartesian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), hsc]))

@[simp]
theorem rotCLM_apply (θ : ℝ) (x : Cartesian) : rotCLM θ x = rotateCartesian θ x := rfl

theorem rotCLM_neg_apply (θ : ℝ) (x : Cartesian) :
    rotCLM θ (rotCLM (-θ) x) = x := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  ext i
  fin_cases i
  · dsimp [rotCLM_apply, rotateCartesian]
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination (x 0) * hsc
  · dsimp [rotCLM_apply, rotateCartesian]
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination (x 1) * hsc
  · simp [rotCLM_apply, rotateCartesian]

theorem rotCLM_mem_cylinderTube (θ : ℝ) {x : Cartesian} (hx : x ∈ cylinderTube) :
    rotCLM θ x ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![(rotCLM θ x) 0, (rotCLM θ x) 1] : Transverse)‖ < 1
  have hx' : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1 := hx
  have hnorm : ‖(WithLp.toLp 2 ![(rotCLM θ x) 0, (rotCLM θ x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [rotCLM_apply, rotateCartesian, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), hsc]
  rw [hnorm]; exact hx'

/-- Reflection `(x₀, x₁, x₂) ↦ (x₀, -x₁, x₂)` as a continuous linear map on `Cartesian`. -/
def reflCLM : Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    { toFun := fun x => !₂[x 0, -x 1, x 2]
      map_add' := fun x y => by ext i; fin_cases i; all_goals (simp; try ring)
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    1
    (fun x => by
      rw [one_mul]
      change ‖(!₂[x 0, -x 1, x 2] : Cartesian)‖ ≤ ‖x‖
      exact le_of_eq (by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
          EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp))

@[simp]
theorem reflCLM_apply (x : Cartesian) : reflCLM x = !₂[x 0, -x 1, x 2] := rfl

theorem reflCLM_reflCLM (x : Cartesian) : reflCLM (reflCLM x) = x := by
  ext i; fin_cases i <;> simp [reflCLM]

theorem reflCLM_mem_cylinderTube {x : Cartesian} (hx : x ∈ cylinderTube) :
    reflCLM x ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![(reflCLM x) 0, (reflCLM x) 1] : Transverse)‖ < 1
  have hx' : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1 := hx
  have hnorm : ‖(WithLp.toLp 2 ![(reflCLM x) 0, (reflCLM x) 1] : Transverse)‖ =
      ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
      EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  rw [hnorm]; exact hx'

private theorem exists_seq_cylinderTube_tendsto (x : ↥cylinderClosure) :
    ∃ s : ℕ → ↥cylinderClosure, (∀ n, (s n).1 ∈ cylinderTube) ∧ Tendsto s atTop (𝓝 x) := by
  have hx : x.1 ∈ closure cylinderTube := x.2
  rw [mem_closure_iff_seq_limit] at hx
  rcases hx with ⟨u, hu, hut⟩
  refine ⟨fun n => ⟨u n, subset_cylinderClosure_of_mem_tube (hu n)⟩, hu, ?_⟩
  exact tendsto_subtype_rng.mpr hut

private theorem hasFDerivAt_tubeValueCLM_of_mem {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : TubeJetTuple L (k + 1) ν F) {x : Cartesian} (hx : x ∈ cylinderTube) :
    HasFDerivAt (tubeValueCLM L (k + 1) ν F u).toCartesian
      (tubeFDerivCLM L k ν F u ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x := by
  have hD := (continuousMultilinearCurryFin0 ℝ Cartesian F).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x
    (u.2.1 0 x hx)
  have hEq : (tubeValueCLM L (k + 1) ν F u).toCartesian =ᶠ[𝓝 x]
      fun y => continuousMultilinearCurryFin0 ℝ Cartesian F ((u.1 0).toCartesian y) := by
    filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
    have hyc := subset_cylinderClosure_of_mem_tube hy
    rw [CylinderHolder.toCartesian_apply_mem _ hyc, CylinderHolder.toCartesian_apply_mem _ hyc]
    rfl
  refine (hD.congr_of_eventuallyEq hEq).congr_fderiv ?_
  ext v
  have hxc := subset_cylinderClosure_of_mem_tube hx
  change ((u.1 (Fin.succ 0)).toCartesian x) (Fin.cons v 0) =
    tubeFDerivCLM L k ν F u ⟨x, hxc⟩ v
  rw [CylinderHolder.toCartesian_apply_mem _ hxc, tubeFDerivCLM_apply]
  congr 1
  ext i; fin_cases i; rfl

private theorem hasFDerivAt_tubeFDerivCLM_of_mem {L : ℝ} {ν : ℝ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (u : TubeJetTuple L 2 ν F) {x : Cartesian} (hx : x ∈ cylinderTube) :
    HasFDerivAt (tubeFDerivCLM L 1 ν F u).toCartesian
      (tubeHessianCLM L ν F u ⟨x, subset_cylinderClosure_of_mem_tube hx⟩) x := by
  have hD := (continuousMultilinearCurryFin1 ℝ Cartesian F).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x
    (u.2.1 1 x hx)
  have hEq : (tubeFDerivCLM L 1 ν F u).toCartesian =ᶠ[𝓝 x]
      fun y => continuousMultilinearCurryFin1 ℝ Cartesian F ((u.1 1).toCartesian y) := by
    filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
    have hyc := subset_cylinderClosure_of_mem_tube hy
    rw [CylinderHolder.toCartesian_apply_mem _ hyc, CylinderHolder.toCartesian_apply_mem _ hyc]
    ext v
    rw [tubeFDerivCLM_apply, continuousMultilinearCurryFin1_apply]
    rfl
  refine (hD.congr_of_eventuallyEq hEq).congr_fderiv ?_
  ext v w
  have hxc := subset_cylinderClosure_of_mem_tube hx
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, continuousMultilinearCurryFin1_apply]
  change ((u.1 (Fin.succ 1)).toCartesian x) (Fin.cons v (Fin.snoc 0 w)) =
    tubeHessianCLM L ν F u ⟨x, hxc⟩ v w
  rw [CylinderHolder.toCartesian_apply_mem _ hxc, tubeHessianCLM_apply]
  congr 1
  ext i; fin_cases i <;> rfl

private theorem tubeVel_val_rotate {L : ℝ} {k : ℕ} {ν : ℝ}
    (u : TubeVel L k ν) (x : ↥cylinderClosure) (θ : ℝ) :
    tubeValueCLM L k ν Cartesian u.1 ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ =
      rotateCartesian θ (tubeValueCLM L k ν Cartesian u.1 x) := by
  rw [tubeValueCLM_apply, tubeValueCLM_apply]
  have h := (u.2 x).1 θ
  refine Eq.trans ?_ h
  dsimp [tubeVal]
  rfl

private theorem tubeVel_val_reflect {L : ℝ} {k : ℕ} {ν : ℝ}
    (u : TubeVel L k ν) (x : ↥cylinderClosure) :
    tubeValueCLM L k ν Cartesian u.1 ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ =
      reflCLM (tubeValueCLM L k ν Cartesian u.1 x) := by
  rw [tubeValueCLM_apply, tubeValueCLM_apply]
  exact (u.2 x).2

private theorem tubePres_val_rotate {L : ℝ} {k : ℕ} {ν : ℝ}
    (p : TubePres L k ν) (x : ↥cylinderClosure) (θ : ℝ) :
    tubeValueCLM L k ν ℝ p.1 ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ =
      tubeValueCLM L k ν ℝ p.1 x := by
  rw [tubeValueCLM_apply, tubeValueCLM_apply]
  have h := (p.2 x).1 θ
  refine Eq.trans ?_ h
  dsimp [tubeVal]
  rfl

private theorem tubePres_val_reflect {L : ℝ} {k : ℕ} {ν : ℝ}
    (p : TubePres L k ν) (x : ↥cylinderClosure) :
    tubeValueCLM L k ν ℝ p.1 ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ =
      tubeValueCLM L k ν ℝ p.1 x := by
  rw [tubeValueCLM_apply, tubeValueCLM_apply]
  exact (p.2 x).2

theorem tubeVel_fderiv_rotate {L : ℝ} {k : ℕ} {ν : ℝ}
    (u : TubeVel L (k + 1) ν) (x : ↥cylinderClosure) (θ : ℝ) (v : Cartesian) :
    tubeFDerivCLM L k ν Cartesian u.1
        ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ (rotateCartesian θ v) =
      rotateCartesian θ (tubeFDerivCLM L k ν Cartesian u.1 x v) := by
  have hTube : ∀ {y : Cartesian} (hy : y ∈ cylinderTube),
      tubeFDerivCLM L k ν Cartesian u.1
          ⟨rotateCartesian θ y, rotateCartesian_mem_cylinderClosure θ (subset_cylinderClosure_of_mem_tube hy)⟩
          (rotateCartesian θ v) =
        rotateCartesian θ (tubeFDerivCLM L k ν Cartesian u.1
          ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ v) := by
    intro y hy
    have hL : HasFDerivAt (fun z => (tubeValueCLM L (k + 1) ν Cartesian u.1).toCartesian (rotCLM θ z))
        ((tubeFDerivCLM L k ν Cartesian u.1
          ⟨rotateCartesian θ y, rotateCartesian_mem_cylinderClosure θ (subset_cylinderClosure_of_mem_tube hy)⟩).comp
          (rotCLM θ)) y :=
      (hasFDerivAt_tubeValueCLM_of_mem u.1 (rotCLM_mem_cylinderTube θ hy)).comp y (rotCLM θ).hasFDerivAt
    have hR : HasFDerivAt (fun z => rotCLM θ ((tubeValueCLM L (k + 1) ν Cartesian u.1).toCartesian z))
        ((rotCLM θ).comp (tubeFDerivCLM L k ν Cartesian u.1
          ⟨y, subset_cylinderClosure_of_mem_tube hy⟩)) y :=
      (rotCLM θ).hasFDerivAt.comp y (hasFDerivAt_tubeValueCLM_of_mem u.1 hy)
    have hEq : (fun z => (tubeValueCLM L (k + 1) ν Cartesian u.1).toCartesian (rotCLM θ z)) =ᶠ[𝓝 y]
        fun z => rotCLM θ ((tubeValueCLM L (k + 1) ν Cartesian u.1).toCartesian z) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
      have hzc := subset_cylinderClosure_of_mem_tube hz
      have hzrc := subset_cylinderClosure_of_mem_tube (rotCLM_mem_cylinderTube θ hz)
      rw [CylinderHolder.toCartesian_apply_mem _ hzrc, CylinderHolder.toCartesian_apply_mem _ hzc]
      exact tubeVel_val_rotate u ⟨z, hzc⟩ θ
    have hDeriv := (hL.congr_of_eventuallyEq hEq.symm).unique hR
    exact DFunLike.congr_fun hDeriv v
  rcases exists_seq_cylinderTube_tendsto x with ⟨s, hs, hst⟩
  have hcL : Tendsto (fun n => tubeFDerivCLM L k ν Cartesian u.1
        ⟨rotateCartesian θ (s n).1, rotateCartesian_mem_cylinderClosure θ (s n).2⟩ (rotateCartesian θ v))
      atTop (𝓝 (tubeFDerivCLM L k ν Cartesian u.1
        ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ (rotateCartesian θ v))) := by
    have hsRot : Tendsto (fun n : ℕ => (⟨rotateCartesian θ (s n).1,
        rotateCartesian_mem_cylinderClosure θ (s n).2⟩ : ↥cylinderClosure))
        atTop (𝓝 ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩) :=
      tendsto_subtype_rng.mpr ((rotCLM θ).continuous.tendsto _ |>.comp (tendsto_subtype_rng.mp hst))
    have hF := ((tubeFDerivCLM L k ν Cartesian u.1).continuous_toFun.tendsto _).comp hsRot
    exact ((ContinuousLinearMap.apply ℝ Cartesian (rotateCartesian θ v)).continuous.tendsto _).comp hF
  have hcR : Tendsto (fun n => rotateCartesian θ (tubeFDerivCLM L k ν Cartesian u.1 (s n) v))
      atTop (𝓝 (rotateCartesian θ (tubeFDerivCLM L k ν Cartesian u.1 x v))) := by
    have hF := ((tubeFDerivCLM L k ν Cartesian u.1).continuous_toFun.tendsto _).comp hst
    have hFv := ((ContinuousLinearMap.apply ℝ Cartesian v).continuous.tendsto _).comp hF
    exact (rotCLM θ).continuous.tendsto _ |>.comp hFv
  have hSeq : (fun n => tubeFDerivCLM L k ν Cartesian u.1
        ⟨rotateCartesian θ (s n).1, rotateCartesian_mem_cylinderClosure θ (s n).2⟩ (rotateCartesian θ v)) =
      fun n => rotateCartesian θ (tubeFDerivCLM L k ν Cartesian u.1 (s n) v) := by
    funext n; exact hTube (hs n)
  rw [hSeq] at hcL
  exact tendsto_nhds_unique hcL hcR

theorem tubeVel_fderiv_reflect {L : ℝ} {k : ℕ} {ν : ℝ}
    (u : TubeVel L (k + 1) ν) (x : ↥cylinderClosure) (v : Cartesian) :
    tubeFDerivCLM L k ν Cartesian u.1
        ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ (reflCLM v) =
      reflCLM (tubeFDerivCLM L k ν Cartesian u.1 x v) := by
  have hTube : ∀ {y : Cartesian} (hy : y ∈ cylinderTube),
      tubeFDerivCLM L k ν Cartesian u.1
          ⟨reflCLM y, reflect_mem_cylinderClosure (subset_cylinderClosure_of_mem_tube hy)⟩ (reflCLM v) =
        reflCLM (tubeFDerivCLM L k ν Cartesian u.1 ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ v) := by
    intro y hy
    have hL : HasFDerivAt (fun z => (tubeValueCLM L (k + 1) ν Cartesian u.1).toCartesian (reflCLM z))
        ((tubeFDerivCLM L k ν Cartesian u.1
          ⟨reflCLM y, reflect_mem_cylinderClosure (subset_cylinderClosure_of_mem_tube hy)⟩).comp
          reflCLM) y :=
      (hasFDerivAt_tubeValueCLM_of_mem u.1 (reflCLM_mem_cylinderTube hy)).comp y reflCLM.hasFDerivAt
    have hR : HasFDerivAt (fun z => reflCLM ((tubeValueCLM L (k + 1) ν Cartesian u.1).toCartesian z))
        (reflCLM.comp (tubeFDerivCLM L k ν Cartesian u.1 ⟨y, subset_cylinderClosure_of_mem_tube hy⟩)) y :=
      reflCLM.hasFDerivAt.comp y (hasFDerivAt_tubeValueCLM_of_mem u.1 hy)
    have hEq : (fun z => (tubeValueCLM L (k + 1) ν Cartesian u.1).toCartesian (reflCLM z)) =ᶠ[𝓝 y]
        fun z => reflCLM ((tubeValueCLM L (k + 1) ν Cartesian u.1).toCartesian z) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
      have hzc := subset_cylinderClosure_of_mem_tube hz
      have hzrc := subset_cylinderClosure_of_mem_tube (reflCLM_mem_cylinderTube hz)
      rw [CylinderHolder.toCartesian_apply_mem _ hzrc, CylinderHolder.toCartesian_apply_mem _ hzc]
      exact tubeVel_val_reflect u ⟨z, hzc⟩
    exact DFunLike.congr_fun ((hL.congr_of_eventuallyEq hEq.symm).unique hR) v
  rcases exists_seq_cylinderTube_tendsto x with ⟨s, hs, hst⟩
  have hcL : Tendsto (fun n => tubeFDerivCLM L k ν Cartesian u.1
        ⟨reflCLM (s n).1, reflect_mem_cylinderClosure (s n).2⟩ (reflCLM v))
      atTop (𝓝 (tubeFDerivCLM L k ν Cartesian u.1 ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ (reflCLM v))) := by
    have hsRefl : Tendsto (fun n : ℕ => (⟨reflCLM (s n).1,
        reflect_mem_cylinderClosure (s n).2⟩ : ↥cylinderClosure))
        atTop (𝓝 ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩) :=
      tendsto_subtype_rng.mpr (reflCLM.continuous.tendsto _ |>.comp (tendsto_subtype_rng.mp hst))
    have hF := ((tubeFDerivCLM L k ν Cartesian u.1).continuous_toFun.tendsto _).comp hsRefl
    exact ((ContinuousLinearMap.apply ℝ Cartesian (reflCLM v)).continuous.tendsto _).comp hF
  have hcR : Tendsto (fun n => reflCLM (tubeFDerivCLM L k ν Cartesian u.1 (s n) v))
      atTop (𝓝 (reflCLM (tubeFDerivCLM L k ν Cartesian u.1 x v))) := by
    have hF := ((tubeFDerivCLM L k ν Cartesian u.1).continuous_toFun.tendsto _).comp hst
    exact reflCLM.continuous.tendsto _ |>.comp
      (((ContinuousLinearMap.apply ℝ Cartesian v).continuous.tendsto _).comp hF)
  have hSeq : (fun n => tubeFDerivCLM L k ν Cartesian u.1
        ⟨reflCLM (s n).1, reflect_mem_cylinderClosure (s n).2⟩ (reflCLM v)) =
      fun n => reflCLM (tubeFDerivCLM L k ν Cartesian u.1 (s n) v) := by
    funext n; exact hTube (hs n)
  rw [hSeq] at hcL
  exact tendsto_nhds_unique hcL hcR

theorem tubeVel_hess_rotate {L ν : ℝ}
    (u : TubeVel L 2 ν) (x : ↥cylinderClosure) (θ : ℝ) (v w : Cartesian) :
    tubeHessianCLM L ν Cartesian u.1
        ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩
        (rotateCartesian θ v) (rotateCartesian θ w) =
      rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1 x v w) := by
  have hTube : ∀ {y : Cartesian} (hy : y ∈ cylinderTube),
      tubeHessianCLM L ν Cartesian u.1
          ⟨rotateCartesian θ y, rotateCartesian_mem_cylinderClosure θ (subset_cylinderClosure_of_mem_tube hy)⟩
          (rotateCartesian θ v) (rotateCartesian θ w) =
        rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1
          ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ v w) := by
    intro y hy
    have hL0 : HasFDerivAt (fun z => (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian (rotCLM θ z))
        ((tubeHessianCLM L ν Cartesian u.1
          ⟨rotateCartesian θ y, rotateCartesian_mem_cylinderClosure θ (subset_cylinderClosure_of_mem_tube hy)⟩).comp
          (rotCLM θ)) y :=
      (hasFDerivAt_tubeFDerivCLM_of_mem u.1 (rotCLM_mem_cylinderTube θ hy)).comp y (rotCLM θ).hasFDerivAt
    have hL := ((ContinuousLinearMap.apply ℝ Cartesian (rotateCartesian θ w)).hasFDerivAt.comp y hL0)
    have hR0 : HasFDerivAt (fun z => (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian z w)
        ((ContinuousLinearMap.apply ℝ Cartesian w).comp (tubeHessianCLM L ν Cartesian u.1
          ⟨y, subset_cylinderClosure_of_mem_tube hy⟩)) y :=
      (ContinuousLinearMap.apply ℝ Cartesian w).hasFDerivAt.comp y (hasFDerivAt_tubeFDerivCLM_of_mem u.1 hy)
    have hR := (rotCLM θ).hasFDerivAt.comp y hR0
    have hEq : (fun z => (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian (rotCLM θ z) (rotateCartesian θ w)) =ᶠ[𝓝 y]
        fun z => rotCLM θ ((tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian z w) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
      have hzc := subset_cylinderClosure_of_mem_tube hz
      have hzrc := subset_cylinderClosure_of_mem_tube (rotCLM_mem_cylinderTube θ hz)
      rw [CylinderHolder.toCartesian_apply_mem _ hzrc, CylinderHolder.toCartesian_apply_mem _ hzc]
      exact tubeVel_fderiv_rotate u ⟨z, hzc⟩ θ w
    have hDeriv := DFunLike.congr_fun ((hL.congr_of_eventuallyEq hEq.symm).unique hR) v
    simpa [ContinuousLinearMap.comp_apply] using hDeriv
  rcases exists_seq_cylinderTube_tendsto x with ⟨s, hs, hst⟩
  have hcL : Tendsto (fun n => tubeHessianCLM L ν Cartesian u.1
        ⟨rotateCartesian θ (s n).1, rotateCartesian_mem_cylinderClosure θ (s n).2⟩
        (rotateCartesian θ v) (rotateCartesian θ w))
      atTop (𝓝 (tubeHessianCLM L ν Cartesian u.1
        ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩
        (rotateCartesian θ v) (rotateCartesian θ w))) := by
    have hsRot : Tendsto (fun n : ℕ => (⟨rotateCartesian θ (s n).1,
        rotateCartesian_mem_cylinderClosure θ (s n).2⟩ : ↥cylinderClosure))
        atTop (𝓝 ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩) :=
      tendsto_subtype_rng.mpr ((rotCLM θ).continuous.tendsto _ |>.comp (tendsto_subtype_rng.mp hst))
    have hF := ((tubeHessianCLM L ν Cartesian u.1).continuous_toFun.tendsto _).comp hsRot
    have hFv := ((ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) (rotateCartesian θ v)).continuous.tendsto _).comp hF
    exact ((ContinuousLinearMap.apply ℝ Cartesian (rotateCartesian θ w)).continuous.tendsto _).comp hFv
  have hcR : Tendsto (fun n => rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1 (s n) v w))
      atTop (𝓝 (rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1 x v w))) := by
    have hF := ((tubeHessianCLM L ν Cartesian u.1).continuous_toFun.tendsto _).comp hst
    have hFv := ((ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) v).continuous.tendsto _).comp hF
    have hFvw := ((ContinuousLinearMap.apply ℝ Cartesian w).continuous.tendsto _).comp hFv
    exact (rotCLM θ).continuous.tendsto _ |>.comp hFvw
  have hSeq : (fun n => tubeHessianCLM L ν Cartesian u.1
        ⟨rotateCartesian θ (s n).1, rotateCartesian_mem_cylinderClosure θ (s n).2⟩
        (rotateCartesian θ v) (rotateCartesian θ w)) =
      fun n => rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1 (s n) v w) := by
    funext n; exact hTube (hs n)
  rw [hSeq] at hcL
  exact tendsto_nhds_unique hcL hcR

theorem tubeVel_hess_reflect {L ν : ℝ}
    (u : TubeVel L 2 ν) (x : ↥cylinderClosure) (v w : Cartesian) :
    tubeHessianCLM L ν Cartesian u.1
        ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ (reflCLM v) (reflCLM w) =
      reflCLM (tubeHessianCLM L ν Cartesian u.1 x v w) := by
  have hTube : ∀ {y : Cartesian} (hy : y ∈ cylinderTube),
      tubeHessianCLM L ν Cartesian u.1
          ⟨reflCLM y, reflect_mem_cylinderClosure (subset_cylinderClosure_of_mem_tube hy)⟩
          (reflCLM v) (reflCLM w) =
        reflCLM (tubeHessianCLM L ν Cartesian u.1
          ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ v w) := by
    intro y hy
    have hL0 : HasFDerivAt (fun z => (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian (reflCLM z))
        ((tubeHessianCLM L ν Cartesian u.1
          ⟨reflCLM y, reflect_mem_cylinderClosure (subset_cylinderClosure_of_mem_tube hy)⟩).comp
          reflCLM) y :=
      (hasFDerivAt_tubeFDerivCLM_of_mem u.1 (reflCLM_mem_cylinderTube hy)).comp y reflCLM.hasFDerivAt
    have hL := ((ContinuousLinearMap.apply ℝ Cartesian (reflCLM w)).hasFDerivAt.comp y hL0)
    have hR0 : HasFDerivAt (fun z => (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian z w)
        ((ContinuousLinearMap.apply ℝ Cartesian w).comp (tubeHessianCLM L ν Cartesian u.1
          ⟨y, subset_cylinderClosure_of_mem_tube hy⟩)) y :=
      (ContinuousLinearMap.apply ℝ Cartesian w).hasFDerivAt.comp y (hasFDerivAt_tubeFDerivCLM_of_mem u.1 hy)
    have hR := reflCLM.hasFDerivAt.comp y hR0
    have hEq : (fun z => (tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian (reflCLM z) (reflCLM w)) =ᶠ[𝓝 y]
        fun z => reflCLM ((tubeFDerivCLM L 1 ν Cartesian u.1).toCartesian z w) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
      have hzc := subset_cylinderClosure_of_mem_tube hz
      have hzrc := subset_cylinderClosure_of_mem_tube (reflCLM_mem_cylinderTube hz)
      rw [CylinderHolder.toCartesian_apply_mem _ hzrc, CylinderHolder.toCartesian_apply_mem _ hzc]
      exact tubeVel_fderiv_reflect u ⟨z, hzc⟩ w
    have hDeriv := DFunLike.congr_fun ((hL.congr_of_eventuallyEq hEq.symm).unique hR) v
    simpa [ContinuousLinearMap.comp_apply] using hDeriv
  rcases exists_seq_cylinderTube_tendsto x with ⟨s, hs, hst⟩
  have hcL : Tendsto (fun n => tubeHessianCLM L ν Cartesian u.1
        ⟨reflCLM (s n).1, reflect_mem_cylinderClosure (s n).2⟩ (reflCLM v) (reflCLM w))
      atTop (𝓝 (tubeHessianCLM L ν Cartesian u.1
        ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ (reflCLM v) (reflCLM w))) := by
    have hsRefl : Tendsto (fun n : ℕ => (⟨reflCLM (s n).1,
        reflect_mem_cylinderClosure (s n).2⟩ : ↥cylinderClosure))
        atTop (𝓝 ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩) :=
      tendsto_subtype_rng.mpr (reflCLM.continuous.tendsto _ |>.comp (tendsto_subtype_rng.mp hst))
    have hF := ((tubeHessianCLM L ν Cartesian u.1).continuous_toFun.tendsto _).comp hsRefl
    have hFv := ((ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) (reflCLM v)).continuous.tendsto _).comp hF
    exact ((ContinuousLinearMap.apply ℝ Cartesian (reflCLM w)).continuous.tendsto _).comp hFv
  have hcR : Tendsto (fun n => reflCLM (tubeHessianCLM L ν Cartesian u.1 (s n) v w))
      atTop (𝓝 (reflCLM (tubeHessianCLM L ν Cartesian u.1 x v w))) := by
    have hF := ((tubeHessianCLM L ν Cartesian u.1).continuous_toFun.tendsto _).comp hst
    have hFv := ((ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) v).continuous.tendsto _).comp hF
    exact reflCLM.continuous.tendsto _ |>.comp
      (((ContinuousLinearMap.apply ℝ Cartesian w).continuous.tendsto _).comp hFv)
  have hSeq : (fun n => tubeHessianCLM L ν Cartesian u.1
        ⟨reflCLM (s n).1, reflect_mem_cylinderClosure (s n).2⟩ (reflCLM v) (reflCLM w)) =
      fun n => reflCLM (tubeHessianCLM L ν Cartesian u.1 (s n) v w) := by
    funext n; exact hTube (hs n)
  rw [hSeq] at hcL
  exact tendsto_nhds_unique hcL hcR

theorem tubePres_fderiv_rotate {L : ℝ} {k : ℕ} {ν : ℝ}
    (p : TubePres L (k + 1) ν) (x : ↥cylinderClosure) (θ : ℝ) (v : Cartesian) :
    tubeFDerivCLM L k ν ℝ p.1
        ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ (rotateCartesian θ v) =
      tubeFDerivCLM L k ν ℝ p.1 x v := by
  have hTube : ∀ {y : Cartesian} (hy : y ∈ cylinderTube),
      tubeFDerivCLM L k ν ℝ p.1
          ⟨rotateCartesian θ y, rotateCartesian_mem_cylinderClosure θ (subset_cylinderClosure_of_mem_tube hy)⟩
          (rotateCartesian θ v) =
        tubeFDerivCLM L k ν ℝ p.1 ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ v := by
    intro y hy
    have hL : HasFDerivAt (fun z => (tubeValueCLM L (k + 1) ν ℝ p.1).toCartesian (rotCLM θ z))
        ((tubeFDerivCLM L k ν ℝ p.1
          ⟨rotateCartesian θ y, rotateCartesian_mem_cylinderClosure θ (subset_cylinderClosure_of_mem_tube hy)⟩).comp
          (rotCLM θ)) y :=
      (hasFDerivAt_tubeValueCLM_of_mem p.1 (rotCLM_mem_cylinderTube θ hy)).comp y (rotCLM θ).hasFDerivAt
    have hR := hasFDerivAt_tubeValueCLM_of_mem p.1 hy
    have hEq : (fun z => (tubeValueCLM L (k + 1) ν ℝ p.1).toCartesian (rotCLM θ z)) =ᶠ[𝓝 y]
        fun z => (tubeValueCLM L (k + 1) ν ℝ p.1).toCartesian z := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
      have hzc := subset_cylinderClosure_of_mem_tube hz
      have hzrc := subset_cylinderClosure_of_mem_tube (rotCLM_mem_cylinderTube θ hz)
      rw [CylinderHolder.toCartesian_apply_mem _ hzrc, CylinderHolder.toCartesian_apply_mem _ hzc]
      exact tubePres_val_rotate p ⟨z, hzc⟩ θ
    exact DFunLike.congr_fun ((hL.congr_of_eventuallyEq hEq.symm).unique hR) v
  rcases exists_seq_cylinderTube_tendsto x with ⟨s, hs, hst⟩
  have hcL : Tendsto (fun n => tubeFDerivCLM L k ν ℝ p.1
        ⟨rotateCartesian θ (s n).1, rotateCartesian_mem_cylinderClosure θ (s n).2⟩ (rotateCartesian θ v))
      atTop (𝓝 (tubeFDerivCLM L k ν ℝ p.1
        ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ (rotateCartesian θ v))) := by
    have hsRot : Tendsto (fun n : ℕ => (⟨rotateCartesian θ (s n).1,
        rotateCartesian_mem_cylinderClosure θ (s n).2⟩ : ↥cylinderClosure))
        atTop (𝓝 ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩) :=
      tendsto_subtype_rng.mpr ((rotCLM θ).continuous.tendsto _ |>.comp (tendsto_subtype_rng.mp hst))
    have hF := ((tubeFDerivCLM L k ν ℝ p.1).continuous_toFun.tendsto _).comp hsRot
    exact ((ContinuousLinearMap.apply ℝ ℝ (rotateCartesian θ v)).continuous.tendsto _).comp hF
  have hcR : Tendsto (fun n => tubeFDerivCLM L k ν ℝ p.1 (s n) v)
      atTop (𝓝 (tubeFDerivCLM L k ν ℝ p.1 x v)) := by
    have hF := ((tubeFDerivCLM L k ν ℝ p.1).continuous_toFun.tendsto _).comp hst
    exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hF
  have hSeq : (fun n => tubeFDerivCLM L k ν ℝ p.1
        ⟨rotateCartesian θ (s n).1, rotateCartesian_mem_cylinderClosure θ (s n).2⟩ (rotateCartesian θ v)) =
      fun n => tubeFDerivCLM L k ν ℝ p.1 (s n) v := by
    funext n; exact hTube (hs n)
  rw [hSeq] at hcL
  exact tendsto_nhds_unique hcL hcR

theorem tubePres_fderiv_reflect {L : ℝ} {k : ℕ} {ν : ℝ}
    (p : TubePres L (k + 1) ν) (x : ↥cylinderClosure) (v : Cartesian) :
    tubeFDerivCLM L k ν ℝ p.1
        ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ (reflCLM v) =
      tubeFDerivCLM L k ν ℝ p.1 x v := by
  have hTube : ∀ {y : Cartesian} (hy : y ∈ cylinderTube),
      tubeFDerivCLM L k ν ℝ p.1
          ⟨reflCLM y, reflect_mem_cylinderClosure (subset_cylinderClosure_of_mem_tube hy)⟩ (reflCLM v) =
        tubeFDerivCLM L k ν ℝ p.1 ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ v := by
    intro y hy
    have hL : HasFDerivAt (fun z => (tubeValueCLM L (k + 1) ν ℝ p.1).toCartesian (reflCLM z))
        ((tubeFDerivCLM L k ν ℝ p.1
          ⟨reflCLM y, reflect_mem_cylinderClosure (subset_cylinderClosure_of_mem_tube hy)⟩).comp
          reflCLM) y :=
      (hasFDerivAt_tubeValueCLM_of_mem p.1 (reflCLM_mem_cylinderTube hy)).comp y reflCLM.hasFDerivAt
    have hR := hasFDerivAt_tubeValueCLM_of_mem p.1 hy
    have hEq : (fun z => (tubeValueCLM L (k + 1) ν ℝ p.1).toCartesian (reflCLM z)) =ᶠ[𝓝 y]
        fun z => (tubeValueCLM L (k + 1) ν ℝ p.1).toCartesian z := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
      have hzc := subset_cylinderClosure_of_mem_tube hz
      have hzrc := subset_cylinderClosure_of_mem_tube (reflCLM_mem_cylinderTube hz)
      rw [CylinderHolder.toCartesian_apply_mem _ hzrc, CylinderHolder.toCartesian_apply_mem _ hzc]
      exact tubePres_val_reflect p ⟨z, hzc⟩
    exact DFunLike.congr_fun ((hL.congr_of_eventuallyEq hEq.symm).unique hR) v
  rcases exists_seq_cylinderTube_tendsto x with ⟨s, hs, hst⟩
  have hcL : Tendsto (fun n => tubeFDerivCLM L k ν ℝ p.1
        ⟨reflCLM (s n).1, reflect_mem_cylinderClosure (s n).2⟩ (reflCLM v))
      atTop (𝓝 (tubeFDerivCLM L k ν ℝ p.1 ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ (reflCLM v))) := by
    have hsRefl : Tendsto (fun n : ℕ => (⟨reflCLM (s n).1,
        reflect_mem_cylinderClosure (s n).2⟩ : ↥cylinderClosure))
        atTop (𝓝 ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩) :=
      tendsto_subtype_rng.mpr (reflCLM.continuous.tendsto _ |>.comp (tendsto_subtype_rng.mp hst))
    have hF := ((tubeFDerivCLM L k ν ℝ p.1).continuous_toFun.tendsto _).comp hsRefl
    exact ((ContinuousLinearMap.apply ℝ ℝ (reflCLM v)).continuous.tendsto _).comp hF
  have hcR : Tendsto (fun n => tubeFDerivCLM L k ν ℝ p.1 (s n) v)
      atTop (𝓝 (tubeFDerivCLM L k ν ℝ p.1 x v)) := by
    have hF := ((tubeFDerivCLM L k ν ℝ p.1).continuous_toFun.tendsto _).comp hst
    exact ((ContinuousLinearMap.apply ℝ ℝ v).continuous.tendsto _).comp hF
  have hSeq : (fun n => tubeFDerivCLM L k ν ℝ p.1
        ⟨reflCLM (s n).1, reflect_mem_cylinderClosure (s n).2⟩ (reflCLM v)) =
      fun n => tubeFDerivCLM L k ν ℝ p.1 (s n) v := by
    funext n; exact hTube (hs n)
  rw [hSeq] at hcL
  exact tendsto_nhds_unique hcL hcR

end O2DerivativeEquivariance

section CoordinatesAndWrappers

local instance (priority := 2000) instProp01TubeVelNormedAddCommGroup (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedAddCommGroup (TubeVel L k ν) :=
  Submodule.normedAddCommGroup (tubeVelSubmodule L k ν)

local instance (priority := 2000) instProp01TubeVelNormedSpace (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedSpace ℝ (TubeVel L k ν) :=
  Submodule.normedSpace (tubeVelSubmodule L k ν)

local instance (priority := 2000) instProp01TubePresNormedAddCommGroup (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedAddCommGroup (TubePres L k ν) :=
  Submodule.normedAddCommGroup (tubePresSubmodule L k ν)

local instance (priority := 2000) instProp01TubePresNormedSpace (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedSpace ℝ (TubePres L k ν) :=
  Submodule.normedSpace (tubePresSubmodule L k ν)

private theorem mem_cylinderClosure_abs_le {x : ↥cylinderClosure} (i : Fin 2) :
    |x.1 (i.castLE (by decide))| ≤ 1 := by
  have hx : ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ ≤ 1 := (mem_cylinderClosure_iff x.1).mp x.2
  have hle : |x.1 (i.castLE (by decide))| ≤ ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ := by
    have hp := PiLp.norm_apply_le (WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse) i
    fin_cases i <;> simpa [Real.norm_eq_abs] using hp
  exact hle.trans hx

private theorem mem_cylinderClosure_perp_norm_le (x : ↥cylinderClosure) :
    ‖(!₂[x.1 0, x.1 1, 0] : Cartesian)‖ ≤ 1 := by
  have hx : ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ ≤ 1 := (mem_cylinderClosure_iff x.1).mp x.2
  refine (le_of_eq ?_).trans hx
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
    EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_two]
  simp

private theorem le_two_mul_rpow_of_le_two {ν d r : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (hd₀ : 0 ≤ d) (hr₀ : 0 ≤ r) (hrd : r ≤ d) (hr2 : r ≤ 2) :
    r ≤ 2 * d ^ ν := by
  by_cases hd1 : d ≤ 1
  · by_cases hd0 : d = 0
    · subst hd0
      have hr0 : r = 0 := le_antisymm hrd hr₀
      subst hr0; positivity
    · have hdpos : 0 < d := lt_of_le_of_ne hd₀ (Ne.symm hd0)
      have h1 : d ≤ d ^ ν := by
        conv_lhs => rw [← Real.rpow_one d]
        exact Real.rpow_le_rpow_of_exponent_ge hdpos hd1 hν₁
      have h2 : d ^ ν ≤ 2 * d ^ ν := le_mul_of_one_le_left (Real.rpow_nonneg hd₀ ν) (by norm_num)
      exact hrd.trans (h1.trans h2)
  · have hd1' : 1 ≤ d := le_of_not_ge hd1
    have h1 : 1 ≤ d ^ ν := Real.one_le_rpow hd1' hν₀
    nlinarith

/-- Transverse coordinate `x ↦ x.1 (i.castLE _)` (`i = 0, 1`) in `CylinderHolder ν ℝ`. -/
def coordCyl0 (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (i : Fin 2) : CylinderHolder ν ℝ :=
  have hCont : Continuous (fun x : ↥cylinderClosure => x.1 (i.castLE (by decide))) :=
    (EuclideanSpace.proj (i.castLE (by decide))).continuous.comp continuous_subtype_val
  have hSup : ∀ x : ↥cylinderClosure, ‖x.1 (i.castLE (by decide))‖ ≤ 1 :=
    fun x => mem_cylinderClosure_abs_le i
  have hInc : ∀ x y : ↥cylinderClosure,
      ‖x.1 (i.castLE (by decide)) - y.1 (i.castLE (by decide))‖ ≤ 2 * dist x.1 y.1 ^ ν :=
    fun x y => by
      have hr2 : ‖x.1 (i.castLE (by decide)) - y.1 (i.castLE (by decide))‖ ≤ 2 := by
        have h1 : |x.1 (i.castLE (by decide))| ≤ 1 := mem_cylinderClosure_abs_le i
        have h2 : |y.1 (i.castLE (by decide))| ≤ 1 := mem_cylinderClosure_abs_le i
        simpa [Real.norm_eq_abs] using
          ((abs_sub (x.1 (i.castLE (by decide))) (y.1 (i.castLE (by decide)))).trans
            (add_le_add h1 h2)).trans_eq (by norm_num)
      have hrd : ‖x.1 (i.castLE (by decide)) - y.1 (i.castLE (by decide))‖ ≤ dist x.1 y.1 := by
        have h := PiLp.norm_apply_le (x.1 - y.1) (i.castLE (by decide))
        simpa [dist_eq_norm, Real.norm_eq_abs] using h
      exact le_two_mul_rpow_of_le_two hν₀ hν₁ dist_nonneg (norm_nonneg _) hrd hr2
  CylinderHolder.ofBounds hCont 1 2 zero_le_one zero_le_two hSup hInc

@[simp]
theorem coordCyl0_apply {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (i : Fin 2) (x : ↥cylinderClosure) :
    coordCyl0 ν hν₀ hν₁ i x = x.1 (i.castLE (by decide)) := rfl

private def perpCLM : Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    { toFun := fun x => !₂[x 0, x 1, 0]
      map_add' := fun x y => by ext i; fin_cases i <;> simp
      map_smul' := fun r x => by ext i; fin_cases i <;> simp }
    1
    (fun x => by
      rw [one_mul]
      change ‖(!₂[x 0, x 1, 0] : Cartesian)‖ ≤ ‖x‖
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg x)).mp (by
        rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp
        exact sq_nonneg (x 2)))

/-- Transverse position vector `x ↦ !₂[x 0, x 1, 0]` in `CylinderHolder ν Cartesian`. -/
def perpCyl0 (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) : CylinderHolder ν Cartesian :=
  CylinderHolder.ofBounds
    (perpCLM.continuous.comp continuous_subtype_val)
    1 2 zero_le_one zero_le_two
    (fun x => mem_cylinderClosure_perp_norm_le x)
    (fun x y => by
      have hr2 : ‖(!₂[x.1 0, x.1 1, 0] : Cartesian) - !₂[y.1 0, y.1 1, 0]‖ ≤ 2 := by
        exact (norm_sub_le _ _).trans
          ((add_le_add (mem_cylinderClosure_perp_norm_le x) (mem_cylinderClosure_perp_norm_le y)).trans_eq
            (by norm_num))
      have hrd : ‖(!₂[x.1 0, x.1 1, 0] : Cartesian) - !₂[y.1 0, y.1 1, 0]‖ ≤ dist x.1 y.1 := by
        have hEq : (!₂[x.1 0, x.1 1, 0] : Cartesian) - !₂[y.1 0, y.1 1, 0] = perpCLM (x.1 - y.1) := by
          ext i; fin_cases i <;> simp [perpCLM]
        rw [hEq]
        exact (perpCLM.le_opNorm (x.1 - y.1)).trans
          (mul_le_of_le_one_left (norm_nonneg _)
            (LinearMap.mkContinuous_norm_le _ zero_le_one _))
      exact le_two_mul_rpow_of_le_two hν₀ hν₁ dist_nonneg (norm_nonneg _) hrd hr2)

@[simp]
theorem perpCyl0_apply {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (x : ↥cylinderClosure) :
    perpCyl0 ν hν₀ hν₁ x = !₂[x.1 0, x.1 1, 0] := rfl

private def coordTube1Arr (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (i : Fin 2) :
    (j : Fin 2) → CylinderHolder ν (SpatialJet Cartesian ℝ j)
  | ⟨0, _⟩ => cylCompLeftCLM (spatialJet0Equiv ℝ).toLinearIsometry.toContinuousLinearMap
      (coordCyl0 ν hν₀ hν₁ i)
  | ⟨1, _⟩ =>
      let g : SpatialJet Cartesian ℝ 1 :=
        (continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm (EuclideanSpace.proj (i.castLE (by decide)))
      have hgNorm : ‖g‖ ≤ 1 := by
        change ‖(continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm
            (EuclideanSpace.proj (i.castLE (by decide)))‖ ≤ 1
        rw [LinearIsometryEquiv.norm_map]
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [one_mul]
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (i.castLE (by decide))
      CylinderHolder.ofBounds continuous_const 1 0 zero_le_one le_rfl
        (fun _ => hgNorm)
        (fun _ _ => by simp)

private theorem coordTube1Arr_mem (L ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (i : Fin 2) :
    coordTube1Arr ν hν₀ hν₁ i ∈ tubeJetSubmodule L 1 ν ℝ := by
  refine ⟨fun j x hx => ?_, fun j x => ?_⟩
  · have hj : j = 0 := Subsingleton.elim j 0
    subst hj
    have hProj : HasFDerivAt (fun y : Cartesian => y (i.castLE (by decide)))
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (i.castLE (by decide))) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (i.castLE (by decide))).hasFDerivAt
    have hLift := (spatialJet0Equiv ℝ).toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp x hProj
    have hEq : (coordTube1Arr ν hν₀ hν₁ i 0).toCartesian =ᶠ[𝓝 x]
        fun y => spatialJet0Equiv ℝ (y (i.castLE (by decide))) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
      have hyc := subset_cylinderClosure_of_mem_tube hy
      rw [CylinderHolder.toCartesian_apply_mem _ hyc]
      dsimp [coordTube1Arr]; rw [cylCompLeftCLM_apply, coordCyl0_apply]
      rfl
    refine (hLift.congr_of_eventuallyEq hEq).congr_fderiv ?_
    ext v w
    have hxc := subset_cylinderClosure_of_mem_tube hx
    rw [continuousMultilinearCurryLeftEquiv_apply, CylinderHolder.toCartesian_apply_mem _ hxc]
    change ((continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm
        (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (i.castLE (by decide)))) (Fin.cons v w) = _
    rw [continuousMultilinearCurryFin1_symm_apply, Fin.cons_zero]
    rfl
  · fin_cases j
    · ext w
      dsimp [coordTube1Arr]
      rw [cylCompLeftCLM_apply, cylCompLeftCLM_apply, coordCyl0_apply, coordCyl0_apply]
      have hshift : (shiftCylinderClosure L x).1 (i.castLE (by decide)) =
          x.1 (i.castLE (by decide)) := by
        fin_cases i <;> simp [shiftCylinderClosure, axialShift]
      rw [hshift]
    · rfl

/-- Transverse coordinate `x ↦ x.1 (i.castLE _)` (`i = 0, 1`) in `TubeJetTuple L 1 ν ℝ`. -/
def coordTubeJet1 (L ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (i : Fin 2) : TubeJetTuple L 1 ν ℝ :=
  ⟨coordTube1Arr ν hν₀ hν₁ i, coordTube1Arr_mem L ν hν₀ hν₁ i⟩

@[simp]
theorem coordTubeJet1_val (L ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (i : Fin 2) (x : ↥cylinderClosure) :
    tubeVal (coordTubeJet1 L ν hν₀ hν₁ i) x = x.1 (i.castLE (by decide)) := by
  dsimp [coordTubeJet1, coordTube1Arr, tubeVal]
  rw [cylCompLeftCLM_apply, coordCyl0_apply]
  exact (continuousMultilinearCurryFin0 ℝ Cartesian ℝ).apply_symm_apply _

private def vel0JetArr {ν : ℝ} (f : CylinderHolder ν Cartesian) :
    (j : Fin 1) → CylinderHolder ν (SpatialJet Cartesian Cartesian j)
  | ⟨0, _⟩ => cylCompLeftCLM (spatialJet0Equiv Cartesian).toLinearIsometry.toContinuousLinearMap f

private theorem vel0JetArr_mem {L ν : ℝ} (f : CylinderHolder ν Cartesian)
    (hper : ∀ x : ↥cylinderClosure, f (shiftCylinderClosure L x) = f x) :
    vel0JetArr f ∈ tubeJetSubmodule L 0 ν Cartesian := by
  refine ⟨fun j => j.elim0, fun j x => ?_⟩
  fin_cases j
  dsimp [vel0JetArr]
  rw [cylCompLeftCLM_apply, cylCompLeftCLM_apply, hper x]

/-- Construct a `TubeVel L 0 ν` from a `CylinderHolder ν Cartesian` that is `L`-periodic and `O(2)`-equivariant. -/
def vel0OfCyl {L ν : ℝ} (f : CylinderHolder ν Cartesian)
    (hper : ∀ x : ↥cylinderClosure, f (shiftCylinderClosure L x) = f x)
    (hrot : ∀ (x : ↥cylinderClosure) (θ : ℝ),
      f ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ = rotateCartesian θ (f x))
    (hrefl : ∀ x : ↥cylinderClosure,
      f ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ = reflCLM (f x)) :
    TubeVel L 0 ν :=
  ⟨⟨vel0JetArr f, vel0JetArr_mem f hper⟩,
    fun x => ⟨fun θ => by
      have ht : tubeVal (⟨vel0JetArr f, vel0JetArr_mem f hper⟩ : TubeJetTuple L 0 ν Cartesian) x = f x := by
        dsimp [tubeVal, vel0JetArr]
        rw [cylCompLeftCLM_apply]
        exact (continuousMultilinearCurryFin0 ℝ Cartesian Cartesian).apply_symm_apply _
      rw [ht, ← hrot x θ]
      dsimp [vel0JetArr]
      rw [cylCompLeftCLM_apply]
      change (spatialJet0Equiv Cartesian (f ⟨rotateCartesian θ x.1, _⟩)) Fin.elim0 = _
      exact (continuousMultilinearCurryFin0 ℝ Cartesian Cartesian).apply_symm_apply _,
      by
      have ht : ∀ y : ↥cylinderClosure,
          tubeVal (⟨vel0JetArr f, vel0JetArr_mem f hper⟩ : TubeJetTuple L 0 ν Cartesian) y = f y := fun y => by
        dsimp [tubeVal, vel0JetArr]
        rw [cylCompLeftCLM_apply]
        exact (continuousMultilinearCurryFin0 ℝ Cartesian Cartesian).apply_symm_apply _
      rw [ht, ht]
      exact hrefl x⟩⟩

@[simp]
theorem vel0OfCyl_val {L ν : ℝ} (f : CylinderHolder ν Cartesian)
    (hper : ∀ x : ↥cylinderClosure, f (shiftCylinderClosure L x) = f x)
    (hrot : ∀ (x : ↥cylinderClosure) (θ : ℝ),
      f ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ = rotateCartesian θ (f x))
    (hrefl : ∀ x : ↥cylinderClosure,
      f ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ = reflCLM (f x))
    (x : ↥cylinderClosure) :
    tubeVal (vel0OfCyl f hper hrot hrefl).1 x = f x := by
  dsimp [vel0OfCyl, vel0JetArr, tubeVal]
  rw [cylCompLeftCLM_apply]
  exact (continuousMultilinearCurryFin0 ℝ Cartesian Cartesian).apply_symm_apply _

private theorem norm_vel0OfCyl_le {L ν : ℝ} (f : CylinderHolder ν Cartesian)
    (hper : ∀ x : ↥cylinderClosure, f (shiftCylinderClosure L x) = f x)
    (hrot : ∀ (x : ↥cylinderClosure) (θ : ℝ),
      f ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ = rotateCartesian θ (f x))
    (hrefl : ∀ x : ↥cylinderClosure,
      f ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ = reflCLM (f x)) :
    ‖vel0OfCyl f hper hrot hrefl‖ ≤ 2 * ‖f‖ := by
  change ‖(vel0OfCyl f hper hrot hrefl).1‖ ≤ 2 * ‖f‖
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j => ?_
  fin_cases j
  dsimp [vel0OfCyl, vel0JetArr]
  have h1 := norm_cylCompLeftCLM_le (σ := ν)
    (spatialJet0Equiv Cartesian).toLinearIsometry.toContinuousLinearMap
  have hIso : ‖(spatialJet0Equiv Cartesian).toLinearIsometry.toContinuousLinearMap‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; change ‖spatialJet0Equiv Cartesian v‖ ≤ ‖v‖
      rw [LinearIsometryEquiv.norm_map]
  have hL := (cylCompLeftCLM (σ := ν)
    (spatialJet0Equiv Cartesian).toLinearIsometry.toContinuousLinearMap).le_opNorm f
  calc ‖cylCompLeftCLM (spatialJet0Equiv Cartesian).toLinearIsometry.toContinuousLinearMap f‖
    _ ≤ (2 * 1) * ‖f‖ := hL.trans (mul_le_mul_of_nonneg_right
        (h1.trans (mul_le_mul_of_nonneg_left hIso zero_le_two)) (norm_nonneg f))
    _ = 2 * ‖f‖ := by ring

/-- Package a linear map into `CylinderHolder ν Cartesian` as a CLM into `TubeVel L 0 ν`. -/
def vel0OpOfCylCLM {L ν : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] CylinderHolder ν Cartesian)
    (hper : ∀ u (x : ↥cylinderClosure), T u (shiftCylinderClosure L x) = T u x)
    (hrot : ∀ u (x : ↥cylinderClosure) (θ : ℝ),
      T u ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ = rotateCartesian θ (T u x))
    (hrefl : ∀ u (x : ↥cylinderClosure),
      T u ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ = reflCLM (T u x)) :
    X →L[ℝ] TubeVel L 0 ν :=
  LinearMap.mkContinuous
    { toFun := fun u => vel0OfCyl (T u) (hper u) (hrot u) (hrefl u)
      map_add' := fun u₁ u₂ => by
        apply Subtype.ext; ext j x w; fin_cases j
        dsimp [vel0OfCyl, vel0JetArr]
        rw [cylCompLeftCLM_apply, cylCompLeftCLM_apply, cylCompLeftCLM_apply,
          map_add, CylinderHolder.coe_add, Pi.add_apply, map_add]
      map_smul' := fun r u => by
        apply Subtype.ext; ext j x w; fin_cases j
        dsimp [vel0OfCyl, vel0JetArr]
        rw [cylCompLeftCLM_apply, cylCompLeftCLM_apply,
          map_smul, CylinderHolder.coe_smul, Pi.smul_apply, map_smul] }
    (2 * ‖T‖)
    (fun u => by
      have h1 := norm_vel0OfCyl_le (L := L) (T u) (hper u) (hrot u) (hrefl u)
      have h2 := T.le_opNorm u
      calc ‖vel0OfCyl (T u) (hper u) (hrot u) (hrefl u)‖
        _ ≤ 2 * ‖T u‖ := h1
        _ ≤ 2 * (‖T‖ * ‖u‖) := by gcongr
        _ = (2 * ‖T‖) * ‖u‖ := by ring)

@[simp]
theorem vel0OpOfCylCLM_val {L ν : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] CylinderHolder ν Cartesian)
    (hper : ∀ u (x : ↥cylinderClosure), T u (shiftCylinderClosure L x) = T u x)
    (hrot : ∀ u (x : ↥cylinderClosure) (θ : ℝ),
      T u ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ = rotateCartesian θ (T u x))
    (hrefl : ∀ u (x : ↥cylinderClosure),
      T u ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ = reflCLM (T u x))
    (u : X) (x : ↥cylinderClosure) :
    tubeVal (vel0OpOfCylCLM T hper hrot hrefl u).1 x = T u x :=
  vel0OfCyl_val (T u) (hper u) (hrot u) (hrefl u) x

/-- Package a linear map into `TubeJetTuple L 1 ν ℝ` that is `O(2)`-invariant as a CLM into `TubePres L 1 ν`. -/
def pres1OpOfTubeCLM {L ν : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] TubeJetTuple L 1 ν ℝ)
    (hrot : ∀ u (x : ↥cylinderClosure) (θ : ℝ),
      tubeVal (T u) ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ = tubeVal (T u) x)
    (hrefl : ∀ u (x : ↥cylinderClosure),
      tubeVal (T u) ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ = tubeVal (T u) x) :
    X →L[ℝ] TubePres L 1 ν :=
  LinearMap.mkContinuous
    { toFun := fun u => ⟨T u, fun x => ⟨fun θ => by
        have h := hrot u x θ
        refine Eq.trans ?_ h
        change (T u).1 0 ⟨!₂[Real.cos θ * x.1 0 - Real.sin θ * x.1 1,
            Real.sin θ * x.1 0 + Real.cos θ * x.1 1, x.1 2], _⟩ Fin.elim0 =
          tubeVal (T u) ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩
        dsimp [tubeVal]
        rfl,
        hrefl u x⟩⟩
      map_add' := fun u₁ u₂ => Subtype.ext (T.map_add u₁ u₂)
      map_smul' := fun r u => Subtype.ext (T.map_smul r u) }
    ‖T‖
    (fun u => T.le_opNorm u)

@[simp]
theorem pres1OpOfTubeCLM_val {L ν : ℝ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (T : X →L[ℝ] TubeJetTuple L 1 ν ℝ)
    (hrot : ∀ u (x : ↥cylinderClosure) (θ : ℝ),
      tubeVal (T u) ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ = tubeVal (T u) x)
    (hrefl : ∀ u (x : ↥cylinderClosure),
      tubeVal (T u) ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ = tubeVal (T u) x)
    (u : X) (x : ↥cylinderClosure) :
    tubeVal (pres1OpOfTubeCLM T hrot hrefl u).1 x = tubeVal (T u) x := rfl

private def smulBilinCLM (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ℝ →L[ℝ] F →L[ℝ] F :=
  LinearMap.mkContinuous₂
    { toFun := fun r =>
        { toFun := fun v => r • v
          map_add' := fun _ _ => smul_add r _ _
          map_smul' := fun s v => smul_comm r s v }
      map_add' := fun r₁ r₂ => LinearMap.ext fun v => add_smul r₁ r₂ v
      map_smul' := fun s r => LinearMap.ext fun v => smul_assoc s r v }
    1
    (fun r v => by
      rw [one_mul]
      change ‖r • v‖ ≤ ‖r‖ * ‖v‖
      rw [norm_smul, Real.norm_eq_abs])

private def axialMulVelCyl (L : ℝ) {ν : ℝ} (hν₀ : 0 ≤ ν)
    (f : HolderProfile L 0 ν) (u : TubeVel L 0 ν) : CylinderHolder ν Cartesian :=
  cylBilinCLM (σ := ν) (smulBilinCLM Cartesian)
    (axialLiftCyl0CLM L hν₀ f) (tubeValueCLM L 0 ν Cartesian u.1)

private theorem axialMulVelCyl_per {L ν : ℝ} (hν₀ : 0 ≤ ν)
    (f : HolderProfile L 0 ν) (u : TubeVel L 0 ν) (x : ↥cylinderClosure) :
    axialMulVelCyl L hν₀ f u (shiftCylinderClosure L x) = axialMulVelCyl L hν₀ f u x := by
  simp only [axialMulVelCyl, cylBilinCLM_apply, axialLiftCyl0CLM_apply, tubeValueCLM_apply]
  have h1 : f ((shiftCylinderClosure L x).1 2 : AddCircle L) = f (x.1 2 : AddCircle L) := by
    change liftCircle L f.val (x.1 2 + L) = liftCircle L f.val (x.1 2)
    exact liftCircle_periodic f.val (x.1 2)
  have h2 : tubeVal u.1 (shiftCylinderClosure L x) = tubeVal u.1 x := by
    dsimp [tubeVal]; rw [u.1.2.2 0 x]
  rw [h1, h2]

private theorem axialMulVelCyl_rot {L ν : ℝ} (hν₀ : 0 ≤ ν)
    (f : HolderProfile L 0 ν) (u : TubeVel L 0 ν) (x : ↥cylinderClosure) (θ : ℝ) :
    axialMulVelCyl L hν₀ f u ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ =
      rotateCartesian θ (axialMulVelCyl L hν₀ f u x) := by
  simp only [axialMulVelCyl, cylBilinCLM_apply, axialLiftCyl0CLM_apply]
  rw [tubeVel_val_rotate u x θ]
  have hz : (rotateCartesian θ x.1 2 : AddCircle L) = (x.1 2 : AddCircle L) := rfl
  rw [hz]
  change f (x.1 2 : AddCircle L) • rotCLM θ (tubeValueCLM L 0 ν Cartesian u.1 x) =
    rotCLM θ (f (x.1 2 : AddCircle L) • tubeValueCLM L 0 ν Cartesian u.1 x)
  exact ((rotCLM θ).map_smul _ _).symm

private theorem axialMulVelCyl_refl {L ν : ℝ} (hν₀ : 0 ≤ ν)
    (f : HolderProfile L 0 ν) (u : TubeVel L 0 ν) (x : ↥cylinderClosure) :
    axialMulVelCyl L hν₀ f u ⟨reflCLM x.1, reflect_mem_cylinderClosure x.2⟩ =
      reflCLM (axialMulVelCyl L hν₀ f u x) := by
  simp only [axialMulVelCyl, cylBilinCLM_apply, axialLiftCyl0CLM_apply]
  rw [tubeVel_val_reflect u x]
  have hz : (reflCLM x.1 2 : AddCircle L) = (x.1 2 : AddCircle L) := rfl
  rw [hz]
  change f (x.1 2 : AddCircle L) • reflCLM (tubeValueCLM L 0 ν Cartesian u.1 x) =
    reflCLM (f (x.1 2 : AddCircle L) • tubeValueCLM L 0 ν Cartesian u.1 x)
  exact (reflCLM.map_smul _ _).symm

private theorem vel0OfCyl_ext {L ν : ℝ} {u v : TubeVel L 0 ν}
    (h : ∀ x : ↥cylinderClosure, tubeVal u.1 x = tubeVal v.1 x) : u = v := by
  apply Subtype.ext
  ext j x w i
  have hj : j = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.mp j.isLt)
  subst hj
  have hw : w = Fin.elim0 := funext fun t => (Nat.not_lt_zero _ t.isLt).elim
  subst hw
  exact congrArg (fun c : Cartesian => c i)
    (by simpa only [tubeVal, continuousMultilinearCurryFin0_apply] using h x)

private theorem tubeVal_vel0_add {L ν : ℝ} (u₁ u₂ : TubeVel L 0 ν) (x : ↥cylinderClosure) :
    tubeVal (u₁ + u₂).1 x = tubeVal u₁.1 x + tubeVal u₂.1 x := by
  rw [← tubeValueCLM_apply (L := L) (k := 0) (ν := ν) (F := Cartesian), Submodule.coe_add,
    map_add, CylinderHolder.coe_add, Pi.add_apply, tubeValueCLM_apply, tubeValueCLM_apply]

private theorem tubeVal_vel0_smul {L ν : ℝ} (r : ℝ) (u : TubeVel L 0 ν) (x : ↥cylinderClosure) :
    tubeVal (r • u).1 x = r • tubeVal u.1 x := by
  rw [← tubeValueCLM_apply (L := L) (k := 0) (ν := ν) (F := Cartesian), Submodule.coe_smul,
    map_smul, CylinderHolder.coe_smul, Pi.smul_apply, tubeValueCLM_apply]

/-- Axial scalar multiplication `HolderProfile L 0 ν →L[ℝ] TubeVel L 0 ν →L[ℝ] TubeVel L 0 ν`. -/
def axialMulVelCLM (L : ℝ) {ν : ℝ} (hν₀ : 0 ≤ ν) :
    HolderProfile L 0 ν →L[ℝ] TubeVel L 0 ν →L[ℝ] TubeVel L 0 ν :=
  let C : ℝ := 2 * ‖cylBilinCLM (σ := ν) (smulBilinCLM Cartesian)‖ *
      ‖axialLiftCyl0CLM L hν₀‖ * ‖tubeValueCLM L 0 ν Cartesian‖
  LinearMap.mkContinuous₂
    { toFun := fun f =>
        { toFun := fun u => vel0OfCyl (axialMulVelCyl L hν₀ f u)
            (axialMulVelCyl_per hν₀ f u) (axialMulVelCyl_rot hν₀ f u) (axialMulVelCyl_refl hν₀ f u)
          map_add' := fun u₁ u₂ => by
            apply vel0OfCyl_ext
            intro x
            change tubeVal (vel0OfCyl (axialMulVelCyl L hν₀ f (u₁ + u₂)) _ _ _).1 x =
              tubeVal (vel0OfCyl (axialMulVelCyl L hν₀ f u₁) _ _ _ +
                vel0OfCyl (axialMulVelCyl L hν₀ f u₂) _ _ _).1 x
            rw [vel0OfCyl_val, tubeVal_vel0_add, vel0OfCyl_val, vel0OfCyl_val]
            simp only [axialMulVelCyl, cylBilinCLM_apply, axialLiftCyl0CLM_apply, tubeValueCLM_apply]
            rw [tubeVal_vel0_add]
            change f (x.1 2 : AddCircle L) • (tubeVal u₁.1 x + tubeVal u₂.1 x) =
              f (x.1 2 : AddCircle L) • tubeVal u₁.1 x + f (x.1 2 : AddCircle L) • tubeVal u₂.1 x
            exact smul_add _ _ _
          map_smul' := fun r u => by
            apply vel0OfCyl_ext
            intro x
            change tubeVal (vel0OfCyl (axialMulVelCyl L hν₀ f (r • u)) _ _ _).1 x =
              tubeVal (r • vel0OfCyl (axialMulVelCyl L hν₀ f u) _ _ _).1 x
            rw [vel0OfCyl_val, tubeVal_vel0_smul, vel0OfCyl_val]
            simp only [axialMulVelCyl, cylBilinCLM_apply, axialLiftCyl0CLM_apply, tubeValueCLM_apply]
            rw [tubeVal_vel0_smul]
            change f (x.1 2 : AddCircle L) • (r • tubeVal u.1 x) =
              r • (f (x.1 2 : AddCircle L) • tubeVal u.1 x)
            exact smul_comm _ _ _ }
      map_add' := fun f₁ f₂ => LinearMap.ext fun u => by
        apply vel0OfCyl_ext
        intro x
        dsimp only [LinearMap.add_apply]
        change tubeVal (vel0OfCyl (axialMulVelCyl L hν₀ (f₁ + f₂) u)
            (axialMulVelCyl_per hν₀ (f₁ + f₂) u) (axialMulVelCyl_rot hν₀ (f₁ + f₂) u)
            (axialMulVelCyl_refl hν₀ (f₁ + f₂) u)).1 x =
          tubeVal (vel0OfCyl (axialMulVelCyl L hν₀ f₁ u)
              (axialMulVelCyl_per hν₀ f₁ u) (axialMulVelCyl_rot hν₀ f₁ u)
              (axialMulVelCyl_refl hν₀ f₁ u) +
            vel0OfCyl (axialMulVelCyl L hν₀ f₂ u)
              (axialMulVelCyl_per hν₀ f₂ u) (axialMulVelCyl_rot hν₀ f₂ u)
              (axialMulVelCyl_refl hν₀ f₂ u)).1 x
        rw [vel0OfCyl_val, tubeVal_vel0_add, vel0OfCyl_val, vel0OfCyl_val]
        simp only [axialMulVelCyl, cylBilinCLM_apply, axialLiftCyl0CLM_apply, tubeValueCLM_apply]
        change (f₁ (x.1 2 : AddCircle L) + f₂ (x.1 2 : AddCircle L)) • tubeVal u.1 x =
          f₁ (x.1 2 : AddCircle L) • tubeVal u.1 x + f₂ (x.1 2 : AddCircle L) • tubeVal u.1 x
        exact add_smul _ _ _
      map_smul' := fun r f => LinearMap.ext fun u => by
        apply vel0OfCyl_ext
        intro x
        dsimp only [LinearMap.smul_apply, RingHom.id_apply]
        change tubeVal (vel0OfCyl (axialMulVelCyl L hν₀ (r • f) u)
            (axialMulVelCyl_per hν₀ (r • f) u) (axialMulVelCyl_rot hν₀ (r • f) u)
            (axialMulVelCyl_refl hν₀ (r • f) u)).1 x =
          tubeVal (r • vel0OfCyl (axialMulVelCyl L hν₀ f u)
            (axialMulVelCyl_per hν₀ f u) (axialMulVelCyl_rot hν₀ f u)
            (axialMulVelCyl_refl hν₀ f u)).1 x
        rw [vel0OfCyl_val, tubeVal_vel0_smul, vel0OfCyl_val]
        simp only [axialMulVelCyl, cylBilinCLM_apply, axialLiftCyl0CLM_apply, tubeValueCLM_apply]
        change (r * f (x.1 2 : AddCircle L)) • tubeVal u.1 x =
          r • (f (x.1 2 : AddCircle L) • tubeVal u.1 x)
        exact mul_smul _ _ _ }
    C
    (fun f u => by
      have h1 := norm_vel0OfCyl_le (L := L) (axialMulVelCyl L hν₀ f u)
        (axialMulVelCyl_per hν₀ f u) (axialMulVelCyl_rot hν₀ f u) (axialMulVelCyl_refl hν₀ f u)
      have hB := ((cylBilinCLM (σ := ν) (smulBilinCLM Cartesian))
        (axialLiftCyl0CLM L hν₀ f)).le_opNorm (tubeValueCLM L 0 ν Cartesian u.1)
      have hB1 := (cylBilinCLM (σ := ν) (smulBilinCLM Cartesian)).le_opNorm
        (axialLiftCyl0CLM L hν₀ f)
      have hA := (axialLiftCyl0CLM L hν₀).le_opNorm f
      have hV := (tubeValueCLM L 0 ν Cartesian).le_opNorm u.1
      have hbase : ‖axialMulVelCyl L hν₀ f u‖ ≤
          ‖cylBilinCLM (σ := ν) (smulBilinCLM Cartesian)‖ *
            ‖axialLiftCyl0CLM L hν₀‖ * ‖tubeValueCLM L 0 ν Cartesian‖ * ‖f‖ * ‖u‖ := by
        calc ‖axialMulVelCyl L hν₀ f u‖
          _ ≤ ‖(cylBilinCLM (σ := ν) (smulBilinCLM Cartesian))
                (axialLiftCyl0CLM L hν₀ f)‖ * ‖tubeValueCLM L 0 ν Cartesian u.1‖ := hB
          _ ≤ (‖cylBilinCLM (σ := ν) (smulBilinCLM Cartesian)‖ *
                ‖axialLiftCyl0CLM L hν₀ f‖) * (‖tubeValueCLM L 0 ν Cartesian‖ * ‖u.1‖) := by
              gcongr
          _ ≤ (‖cylBilinCLM (σ := ν) (smulBilinCLM Cartesian)‖ *
                (‖axialLiftCyl0CLM L hν₀‖ * ‖f‖)) * (‖tubeValueCLM L 0 ν Cartesian‖ * ‖u‖) := by
              gcongr; rfl
          _ = _ := by ring
      calc ‖vel0OfCyl (axialMulVelCyl L hν₀ f u) (axialMulVelCyl_per hν₀ f u)
            (axialMulVelCyl_rot hν₀ f u) (axialMulVelCyl_refl hν₀ f u)‖
        _ ≤ 2 * ‖axialMulVelCyl L hν₀ f u‖ := h1
        _ ≤ 2 * (‖cylBilinCLM (σ := ν) (smulBilinCLM Cartesian)‖ *
              ‖axialLiftCyl0CLM L hν₀‖ * ‖tubeValueCLM L 0 ν Cartesian‖ * ‖f‖ * ‖u‖) := by
            gcongr
        _ = C * ‖f‖ * ‖u‖ := by dsimp [C]; ring)

@[simp]
theorem axialMulVelCLM_val {L : ℝ} {ν : ℝ} (hν₀ : 0 ≤ ν)
    (f : HolderProfile L 0 ν) (u : TubeVel L 0 ν) (x : ↥cylinderClosure) :
    tubeVal (axialMulVelCLM L hν₀ f u).1 x = f (x.1 2 : AddCircle L) • tubeVal u.1 x := by
  dsimp [axialMulVelCLM]
  rw [vel0OfCyl_val]
  simp only [axialMulVelCyl, cylBilinCLM_apply, axialLiftCyl0CLM_apply, tubeValueCLM_apply]
  rfl

private def axialMulPresBase (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (f : HolderProfile L 1 ν) (p : TubePres L 1 ν) : TubeJetTuple L 1 ν ℝ :=
  tubeJet1BilinCLM L ν (ContinuousLinearMap.mul ℝ ℝ) (axialLiftTubeJet1CLM L hν₀ hν₁ f) p.1

private theorem axialMulPresBase_mem (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (f : HolderProfile L 1 ν) (p : TubePres L 1 ν) :
    axialMulPresBase L hν₀ hν₁ f p ∈ tubePresSubmodule L 1 ν := by
  intro x
  refine ⟨fun θ => ?_, ?_⟩
  · have hval : tubeVal (axialMulPresBase L hν₀ hν₁ f p)
          ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ =
        tubeVal (axialMulPresBase L hν₀ hν₁ f p) x := by
      dsimp [axialMulPresBase]
      rw [tubeJet1BilinCLM_val, tubeJet1BilinCLM_val, ContinuousLinearMap.mul_apply',
        ContinuousLinearMap.mul_apply', axialLiftTubeJet1CLM_val, axialLiftTubeJet1CLM_val]
      have hz : (rotateCartesian θ x.1 2 : AddCircle L) = (x.1 2 : AddCircle L) := rfl
      have hp : tubeVal p.1 ⟨rotateCartesian θ x.1, rotateCartesian_mem_cylinderClosure θ x.2⟩ =
          tubeVal p.1 x := by
        simpa only [tubeValueCLM_apply] using tubePres_val_rotate p x θ
      rw [hz, hp]
    refine Eq.trans ?_ hval
    dsimp [tubeVal]
    rfl
  · dsimp [axialMulPresBase]
    rw [tubeJet1BilinCLM_val, tubeJet1BilinCLM_val, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.mul_apply', axialLiftTubeJet1CLM_val, axialLiftTubeJet1CLM_val]
    have hz : (!₂[x.1 0, -x.1 1, x.1 2] 2 : AddCircle L) = (x.1 2 : AddCircle L) := rfl
    have hp : tubeVal p.1 ⟨!₂[x.1 0, -x.1 1, x.1 2], reflect_mem_cylinderClosure x.2⟩ =
        tubeVal p.1 x := by
      simpa only [tubeValueCLM_apply, reflCLM_apply] using tubePres_val_reflect p x
    rw [hz, hp]

private theorem axialMulPresBase_add_left (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν ≤ 1) (f₁ f₂ : HolderProfile L 1 ν) (p : TubePres L 1 ν) :
    axialMulPresBase L hν₀ hν₁ (f₁ + f₂) p =
      axialMulPresBase L hν₀ hν₁ f₁ p + axialMulPresBase L hν₀ hν₁ f₂ p := by
  dsimp [axialMulPresBase]
  rw [map_add, map_add]
  rfl

private theorem axialMulPresBase_smul_left (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν)
    (hν₁ : ν ≤ 1) (r : ℝ) (f : HolderProfile L 1 ν) (p : TubePres L 1 ν) :
    axialMulPresBase L hν₀ hν₁ (r • f) p = r • axialMulPresBase L hν₀ hν₁ f p := by
  dsimp [axialMulPresBase]
  rw [map_smul, map_smul]
  rfl

/-- Axial scalar multiplication `HolderProfile L 1 ν →L[ℝ] TubePres L 1 ν →L[ℝ] TubePres L 1 ν`. -/
def axialMulPresCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →L[ℝ] TubePres L 1 ν →L[ℝ] TubePres L 1 ν :=
  let C : ℝ := (6 * ‖ContinuousLinearMap.mul ℝ ℝ‖ + 1) * ‖axialLiftTubeJet1CLM L hν₀ hν₁‖
  LinearMap.mkContinuous₂
    { toFun := fun f =>
        { toFun := fun p => ⟨axialMulPresBase L hν₀ hν₁ f p, axialMulPresBase_mem L hν₀ hν₁ f p⟩
          map_add' := fun p₁ p₂ => Subtype.ext (by
            dsimp [axialMulPresBase]
            rw [map_add])
          map_smul' := fun r p => Subtype.ext (by
            dsimp [axialMulPresBase]
            rw [map_smul]) }
      map_add' := fun f₁ f₂ => LinearMap.ext fun p =>
        Subtype.ext (axialMulPresBase_add_left L hν₀ hν₁ f₁ f₂ p)
      map_smul' := fun r f => LinearMap.ext fun p =>
        Subtype.ext (axialMulPresBase_smul_left L hν₀ hν₁ r f p) }
    C
    (fun f p => by
      change ‖axialMulPresBase L hν₀ hν₁ f p‖ ≤ C * ‖f‖ * ‖p‖
      have h1 : ‖axialMulPresBase L hν₀ hν₁ f p‖ ≤
          (6 * ‖ContinuousLinearMap.mul ℝ ℝ‖ + 1) *
            ‖axialLiftTubeJet1CLM L hν₀ hν₁ f‖ * ‖p.1‖ := by
        dsimp [axialMulPresBase]
        exact (norm_tubeJet1BilinVal_le (ContinuousLinearMap.mul ℝ ℝ)
          (axialLiftTubeJet1CLM L hν₀ hν₁ f) p.1)
      have h3 := (axialLiftTubeJet1CLM L hν₀ hν₁).le_opNorm f
      have hle : (6 * ‖ContinuousLinearMap.mul ℝ ℝ‖ + 1) *
            ‖axialLiftTubeJet1CLM L hν₀ hν₁ f‖ * ‖p.1‖ ≤ C * ‖f‖ * ‖p‖ := by
        have hp : ‖p.1‖ = ‖p‖ := rfl
        rw [hp]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h3 (by positivity)) (norm_nonneg p)).trans_eq ?_
        dsimp [C]; ring
      exact h1.trans hle)

@[simp]
theorem axialMulPresCLM_val {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (f : HolderProfile L 1 ν) (p : TubePres L 1 ν) (x : ↥cylinderClosure) :
    tubeVal (axialMulPresCLM L hν₀ hν₁ f p).1 x = f (x.1 2 : AddCircle L) * tubeVal p.1 x := by
  change tubeVal (axialMulPresBase L hν₀ hν₁ f p) x = _
  dsimp [axialMulPresBase]
  rw [tubeJet1BilinCLM_val, ContinuousLinearMap.mul_apply', axialLiftTubeJet1CLM_val]

private def constAxialHolder (ν c : ℝ) : CylinderHolder ν Cartesian :=
  CylinderHolder.ofBounds
    (continuous_const : Continuous (fun _ : ↥cylinderClosure =>
      c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
    |c| 0 (abs_nonneg c) le_rfl
    (fun _ => by
      have hn : ‖(EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ = 1 := by
        simp [PiLp.norm_single]
      rw [norm_smul, hn, mul_one, Real.norm_eq_abs])
    (fun _ _ => by simp)

@[simp]
private theorem constAxialHolder_apply (ν c : ℝ) (x : ↥cylinderClosure) :
    constAxialHolder ν c x = c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl

private theorem norm_constAxialHolder_le (ν c : ℝ) : ‖constAxialHolder ν c‖ ≤ ‖c‖ := by
  refine (CylinderHolder.norm_ofBounds_le _ |c| 0 (abs_nonneg c) le_rfl _ _).trans_eq ?_
  rw [add_zero, Real.norm_eq_abs]

private def constAxialCylCLM (ν : ℝ) : ℝ →L[ℝ] CylinderHolder ν Cartesian :=
  LinearMap.mkContinuous
    { toFun := constAxialHolder ν
      map_add' := fun c₁ c₂ => by
        ext x
        rw [CylinderHolder.coe_add, Pi.add_apply, constAxialHolder_apply,
          constAxialHolder_apply, constAxialHolder_apply, add_smul]
      map_smul' := fun r c => by
        ext x
        rw [CylinderHolder.coe_smul, Pi.smul_apply, constAxialHolder_apply,
          constAxialHolder_apply, smul_assoc]; rfl }
    1
    (fun c => by rw [one_mul]; exact norm_constAxialHolder_le ν c)

/-- Constant axial vector `ℓ ↦ ℓ • e₂` in `TubeVel L 0 ν`. -/
def constAxialVelCLM (L ν : ℝ) : ℝ →L[ℝ] TubeVel L 0 ν :=
  vel0OpOfCylCLM (constAxialCylCLM ν)
    (fun _ _ => rfl)
    (fun c _ θ => by
      change c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
        rotateCartesian θ (c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ext i; fin_cases i <;> simp [rotateCartesian])
    (fun c _ => by
      change c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) =
        reflCLM (c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      ext i; fin_cases i <;> simp)

@[simp]
theorem constAxialVelCLM_val {L ν : ℝ} (c : ℝ) (x : ↥cylinderClosure) :
    tubeVal (constAxialVelCLM L ν c).1 x = c • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := rfl

/-- Restriction of `p : TubePres L 1 ν` to the wall line `r = 1` as a `HolderProfile L 1 ν`. -/
def wallPresCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    TubePres L 1 ν →L[ℝ] HolderProfile L 1 ν :=
  (tubeLineProfile1CLM L hν₀ hν₁).comp (Submodule.subtypeL (tubePresSubmodule L 1 ν))

@[simp]
theorem liftCircle_wallPresCLM {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (p : TubePres L 1 ν) (z : ℝ) :
    liftCircle L (wallPresCLM L hν₀ hν₁ p) z =
      tubeVal p.1 ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩ := by
  dsimp [wallPresCLM]
  exact tubeLineProfile1CLM_apply hν₀ hν₁ p.1 z

/-- Matrix-entry projection `(Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ` sending `A ↦ (A e_i) j`. -/
def matEntryCLM (i j : Fin 3) : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).comp
    (ContinuousLinearMap.apply ℝ Cartesian (EuclideanSpace.single i (1 : ℝ)))

@[simp]
theorem matEntryCLM_apply (i j : Fin 3) (A : Cartesian →L[ℝ] Cartesian) :
    matEntryCLM i j A = (A (EuclideanSpace.single i (1 : ℝ))) j := rfl

/-- Restriction of the wall derivative `(D_x u (1, 0, z) e_i) j` into `HolderProfile L 1 ν`. -/
def wallVelDerivCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (i j : Fin 3) :
    TubeVel L 2 ν →L[ℝ] HolderProfile L 1 ν :=
  (tubeLineComponent1CLM L hν₀ hν₁ (matEntryCLM i j)).comp
    ((tubeDerivCLM L 1 ν Cartesian).comp (Submodule.subtypeL (tubeVelSubmodule L 2 ν)))

@[simp]
theorem liftCircle_wallVelDerivCLM {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (i j : Fin 3) (u : TubeVel L 2 ν) (z : ℝ) :
    liftCircle L (wallVelDerivCLM L hν₀ hν₁ i j u) z =
      (tubeFDerivCLM L 1 ν Cartesian u.1
        ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
        (EuclideanSpace.single i (1 : ℝ))) j := by
  change liftCircle L (tubeLineComponent1CLM L hν₀ hν₁ (matEntryCLM i j)
      (tubeDerivCLM L 1 ν Cartesian u.1)) z = _
  rw [tubeLineComponent1CLM_apply, matEntryCLM_apply, tubeDerivCLM_val]

/-- Fundamental domain `{x ∈ cylinderTube | x 2 ∈ [0, L)}` in fixed cylinder coordinates. -/
def cylinderFund (L : ℝ) : Set Cartesian :=
  {x : Cartesian | x 2 ∈ Set.Ico 0 L ∧ x ∈ cylinderTube}

theorem measurableSet_cylinderFund (L : ℝ) : MeasurableSet (cylinderFund L) := by
  have h1 : MeasurableSet {x : Cartesian | x 2 ∈ Set.Ico 0 L} :=
    measurableSet_Ico.preimage (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.measurable
  have h2 : MeasurableSet cylinderTube := isOpen_cylinderTube.measurableSet
  exact h1.inter h2

theorem isBounded_cylinderFund (L : ℝ) : Bornology.IsBounded (cylinderFund L) := by
  refine isBounded_iff_forall_norm_le.mpr ⟨2 + |L|, fun x hx => ?_⟩
  have h01 : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < 1 := hx.2
  have hx0 : |x 0| ≤ 1 :=
    (by simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) 0 : |x 0| ≤ _).trans h01.le
  have hx1 : |x 1| ≤ 1 :=
    (by simpa [Real.norm_eq_abs] using
      PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) 1 : |x 1| ≤ _).trans h01.le
  have hx2 : |x 2| ≤ |L| := by
    rw [abs_of_nonneg hx.1.1]
    exact hx.1.2.le.trans (le_abs_self L)
  have hsq : ‖x‖ ^ 2 ≤ (2 + |L|) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    have h0' : (x 0) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx0]
    have h1' : (x 1) ^ 2 ≤ 1 := by nlinarith [abs_le.mp hx1]
    have h2' : (x 2) ^ 2 ≤ |L| ^ 2 := by nlinarith [abs_le.mp hx2, abs_nonneg L]
    nlinarith [abs_nonneg L]
  exact (sq_le_sq₀ (norm_nonneg x) (by positivity)).mp hsq

open Classical in
private def axialIntegrand {L ν : ℝ} (f : HolderProfile L 0 ν) (u : TubeVel L 2 ν)
    (x : Cartesian) : ℝ :=
  if hx : x ∈ cylinderClosure then liftCircle L f.val (x 2) * (tubeVal u.1 ⟨x, hx⟩) 2 else 0

open Classical in
private theorem continuousOn_axialIntegrand {L ν : ℝ}
    (f : HolderProfile L 0 ν) (u : TubeVel L 2 ν) :
    ContinuousOn (axialIntegrand f u) (cylinderFund L) := by
  have hsub : cylinderFund L ⊆ cylinderClosure :=
    fun _ hx => subset_cylinderClosure_of_mem_tube hx.2
  have hf : Continuous (fun x : ↥cylinderClosure => liftCircle L f.val (x.1 2)) :=
    f.property.1.continuous.comp
      ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp continuous_subtype_val)
  have hu : Continuous (fun x : ↥cylinderClosure => (tubeValueCLM L 2 ν Cartesian u.1 x) 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).continuous.comp
      (tubeValueCLM L 2 ν Cartesian u.1).continuous_toFun
  have hC : Continuous (fun x : ↥cylinderClosure => axialIntegrand f u x.1) := by
    refine (hf.mul hu).congr fun x => ?_
    dsimp [axialIntegrand]
    simp only [x.2, ↓reduceDIte, tubeValueCLM_apply]
  exact (continuousOn_iff_continuous_domRestrict.mpr hC).mono hsub

open Classical in
private theorem norm_axialIntegrand_le {L ν : ℝ}
    (f : HolderProfile L 0 ν) (u : TubeVel L 2 ν) (x : Cartesian) :
    ‖axialIntegrand f u x‖ ≤ (‖tubeValueCLM L 2 ν Cartesian‖ + 1) * ‖f‖ * ‖u‖ := by
  set M : ℝ := ‖tubeValueCLM L 2 ν Cartesian‖ + 1
  by_cases hx : x ∈ cylinderClosure
  · dsimp [axialIntegrand]
    simp only [hx, ↓reduceDIte]
    change |liftCircle L f.val (x 2) * (tubeVal u.1 ⟨x, hx⟩) 2| ≤ M * ‖f‖ * ‖u‖
    rw [abs_mul]
    have hf : |liftCircle L f.val (x 2)| ≤ ‖f‖ := by
      simpa [circleJet, iteratedDeriv_zero] using abs_circleJet_le_norm f le_rfl (x 2)
    have hu : |(tubeVal u.1 ⟨x, hx⟩) 2| ≤ M * ‖u‖ := by
      have hp : |(tubeVal u.1 ⟨x, hx⟩) 2| ≤ ‖tubeVal u.1 ⟨x, hx⟩‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (tubeVal u.1 ⟨x, hx⟩) 2
      have h3 : ‖tubeVal u.1 ⟨x, hx⟩‖ ≤ ‖tubeValueCLM L 2 ν Cartesian u.1‖ := by
        rw [← tubeValueCLM_apply]; exact CylinderHolder.norm_apply_le _ _
      have h4 : ‖tubeValueCLM L 2 ν Cartesian u.1‖ ≤ M * ‖u‖ :=
        ((tubeValueCLM L 2 ν Cartesian).le_opNorm u.1).trans
          (mul_le_mul_of_nonneg_right (by dsimp [M]; linarith) (norm_nonneg u))
      exact hp.trans (h3.trans h4)
    exact (mul_le_mul hf hu (abs_nonneg _) (norm_nonneg f)).trans_eq (by ring)
  · dsimp [axialIntegrand]
    simp only [hx, ↓reduceDIte]
    change |0| ≤ M * ‖f‖ * ‖u‖
    rw [abs_zero]
    exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg f)) (norm_nonneg u)

open Classical in
private theorem integrableOn_axialIntegrand {L ν : ℝ}
    (f : HolderProfile L 0 ν) (u : TubeVel L 2 ν) :
    IntegrableOn (axialIntegrand f u) (cylinderFund L) :=
  IntegrableOn.of_bound (isBounded_cylinderFund L).measure_lt_top
    ((continuousOn_axialIntegrand f u).aestronglyMeasurable (measurableSet_cylinderFund L))
    ((‖tubeValueCLM L 2 ν Cartesian‖ + 1) * ‖f‖ * ‖u‖)
    (ae_of_all _ fun x => norm_axialIntegrand_le f u x)

open Classical in
private theorem axialIntegral_add_right {L ν : ℝ} (f : HolderProfile L 0 ν)
    (u₁ u₂ : TubeVel L 2 ν) :
    (∫ x in cylinderFund L, axialIntegrand f (u₁ + u₂) x) =
      (∫ x in cylinderFund L, axialIntegrand f u₁ x) +
        (∫ x in cylinderFund L, axialIntegrand f u₂ x) := by
  have hEq : Set.EqOn (axialIntegrand f (u₁ + u₂))
      (fun x => axialIntegrand f u₁ x + axialIntegrand f u₂ x) (cylinderFund L) := fun x hx => by
    have hxc := subset_cylinderClosure_of_mem_tube hx.2
    dsimp [axialIntegrand]; simp only [hxc, ↓reduceDIte]
    have hu : tubeVal (u₁.1 + u₂.1) ⟨x, hxc⟩ = tubeVal u₁.1 ⟨x, hxc⟩ + tubeVal u₂.1 ⟨x, hxc⟩ := by
      rw [← tubeValueCLM_apply (L := L) (k := 2) (ν := ν) (F := Cartesian), map_add,
        CylinderHolder.coe_add, Pi.add_apply, tubeValueCLM_apply, tubeValueCLM_apply]
    rw [hu, PiLp.add_apply, mul_add]
  rw [setIntegral_congr_fun (measurableSet_cylinderFund L) hEq]
  exact integral_add (integrableOn_axialIntegrand f u₁) (integrableOn_axialIntegrand f u₂)

open Classical in
private theorem axialIntegral_smul_right {L ν : ℝ} (f : HolderProfile L 0 ν)
    (r : ℝ) (u : TubeVel L 2 ν) :
    (∫ x in cylinderFund L, axialIntegrand f (r • u) x) =
      r * (∫ x in cylinderFund L, axialIntegrand f u x) := by
  have hEq : Set.EqOn (axialIntegrand f (r • u))
      (fun x => r * axialIntegrand f u x) (cylinderFund L) := fun x hx => by
    have hxc := subset_cylinderClosure_of_mem_tube hx.2
    dsimp [axialIntegrand]; simp only [hxc, ↓reduceDIte]
    have hu : tubeVal (r • u.1) ⟨x, hxc⟩ = r • tubeVal u.1 ⟨x, hxc⟩ := by
      rw [← tubeValueCLM_apply (L := L) (k := 2) (ν := ν) (F := Cartesian), map_smul,
        CylinderHolder.coe_smul, Pi.smul_apply, tubeValueCLM_apply]
    rw [hu, PiLp.smul_apply, smul_eq_mul]; ring
  rw [setIntegral_congr_fun (measurableSet_cylinderFund L) hEq, integral_const_mul]

open Classical in
private theorem axialIntegral_add_left {L ν : ℝ} (f₁ f₂ : HolderProfile L 0 ν)
    (u : TubeVel L 2 ν) :
    (∫ x in cylinderFund L, axialIntegrand (f₁ + f₂) u x) =
      (∫ x in cylinderFund L, axialIntegrand f₁ u x) +
        (∫ x in cylinderFund L, axialIntegrand f₂ u x) := by
  have hEq : Set.EqOn (axialIntegrand (f₁ + f₂) u)
      (fun x => axialIntegrand f₁ u x + axialIntegrand f₂ u x) (cylinderFund L) := fun x hx => by
    have hxc := subset_cylinderClosure_of_mem_tube hx.2
    dsimp [axialIntegrand]; simp only [hxc, ↓reduceDIte]
    change (liftCircle L f₁.val (x 2) + liftCircle L f₂.val (x 2)) * _ = _
    rw [add_mul]
  rw [setIntegral_congr_fun (measurableSet_cylinderFund L) hEq]
  exact integral_add (integrableOn_axialIntegrand f₁ u) (integrableOn_axialIntegrand f₂ u)

open Classical in
private theorem axialIntegral_smul_left {L ν : ℝ} (r : ℝ) (f : HolderProfile L 0 ν)
    (u : TubeVel L 2 ν) :
    (∫ x in cylinderFund L, axialIntegrand (r • f) u x) =
      r * (∫ x in cylinderFund L, axialIntegrand f u x) := by
  have hEq : Set.EqOn (axialIntegrand (r • f) u)
      (fun x => r * axialIntegrand f u x) (cylinderFund L) := fun x hx => by
    have hxc := subset_cylinderClosure_of_mem_tube hx.2
    dsimp [axialIntegrand]; simp only [hxc, ↓reduceDIte]
    change (r * liftCircle L f.val (x 2)) * _ = _
    ring
  rw [setIntegral_congr_fun (measurableSet_cylinderFund L) hEq, integral_const_mul]

open Classical in
/-- Bilinear axial integral `(f, u) ↦ ∫_{cylinderFund L} f(x₂) u₂(x) dx`. -/
def axialIntegralBilinCLM (L ν : ℝ) :
    HolderProfile L 0 ν →L[ℝ] TubeVel L 2 ν →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun f =>
        { toFun := fun u => ∫ x in cylinderFund L, axialIntegrand f u x
          map_add' := axialIntegral_add_right f
          map_smul' := fun r u => axialIntegral_smul_right f r u }
      map_add' := fun f₁ f₂ => LinearMap.ext fun u => axialIntegral_add_left f₁ f₂ u
      map_smul' := fun r f => LinearMap.ext fun u => axialIntegral_smul_left r f u }
    ((volume (cylinderFund L)).toReal * (‖tubeValueCLM L 2 ν Cartesian‖ + 1))
    (fun f u => by
      change ‖∫ x in cylinderFund L, axialIntegrand f u x‖ ≤
        ((volume (cylinderFund L)).toReal * (‖tubeValueCLM L 2 ν Cartesian‖ + 1)) * ‖f‖ * ‖u‖
      have hvol : volume (cylinderFund L) < ⊤ := (isBounded_cylinderFund L).measure_lt_top
      have h1 := norm_setIntegral_le_of_norm_le_const hvol (fun x _ => norm_axialIntegrand_le f u x)
      rw [Measure.real_def] at h1
      exact h1.trans_eq (by ring))

open Classical in
@[simp]
theorem axialIntegralBilinCLM_apply {L ν : ℝ}
    (f : HolderProfile L 0 ν) (u : TubeVel L 2 ν) :
    axialIntegralBilinCLM L ν f u =
      ∫ x in cylinderFund L,
        if hx : x ∈ cylinderClosure then liftCircle L f.val (x 2) * (tubeVal u.1 ⟨x, hx⟩) 2 else 0 := rfl

end CoordinatesAndWrappers

section TubeDifferentialOps

local instance (priority := 2000) instProp01OpsTubeVelNormedAddCommGroup (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedAddCommGroup (TubeVel L k ν) :=
  Submodule.normedAddCommGroup (tubeVelSubmodule L k ν)

local instance (priority := 2000) instProp01OpsTubeVelNormedSpace (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedSpace ℝ (TubeVel L k ν) :=
  Submodule.normedSpace (tubeVelSubmodule L k ν)

local instance (priority := 2000) instProp01OpsTubePresNormedAddCommGroup (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedAddCommGroup (TubePres L k ν) :=
  Submodule.normedAddCommGroup (tubePresSubmodule L k ν)

local instance (priority := 2000) instProp01OpsTubePresNormedSpace (L : ℝ) (k : ℕ) (ν : ℝ) :
    NormedSpace ℝ (TubePres L k ν) :=
  Submodule.normedSpace (tubePresSubmodule L k ν)

private def e0 : Cartesian := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
private def e1 : Cartesian := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
private def e2 : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)

private theorem rotateCartesian_neg_apply (θ : ℝ) (v : Cartesian) :
    rotateCartesian θ (rotateCartesian (-θ) v) = v := by
  rw [← rotCLM_apply, ← rotCLM_apply, rotCLM_neg_apply]

private theorem rotateCartesian_neg_e0 (θ : ℝ) :
    rotateCartesian (-θ) e0 = Real.cos θ • e0 - Real.sin θ • e1 := by
  ext i; fin_cases i <;> simp [rotateCartesian, e0, e1, Real.cos_neg, Real.sin_neg]

private theorem rotateCartesian_neg_e1 (θ : ℝ) :
    rotateCartesian (-θ) e1 = Real.sin θ • e0 + Real.cos θ • e1 := by
  ext i; fin_cases i <;> simp [rotateCartesian, e0, e1, Real.cos_neg, Real.sin_neg]

private theorem rotateCartesian_e2 (θ : ℝ) : rotateCartesian θ e2 = e2 := by
  ext i; fin_cases i <;> simp [rotateCartesian, e2]

private theorem reflCLM_e0 : reflCLM e0 = e0 := by
  ext i; fin_cases i <;> simp [reflCLM_apply, e0]

private theorem reflCLM_e1 : reflCLM e1 = -e1 := by
  ext i; fin_cases i <;> simp [reflCLM_apply, e1]

private theorem reflCLM_e2 : reflCLM e2 = e2 := by
  ext i; fin_cases i <;> simp [reflCLM_apply, e2]

private theorem rotateCartesian_perp (θ : ℝ) (x : Cartesian) :
    rotateCartesian θ !₂[x 0, x 1, 0] =
      !₂[(rotateCartesian θ x) 0, (rotateCartesian θ x) 1, 0] := by
  ext i; fin_cases i <;> simp [rotateCartesian]

private theorem reflCLM_perp (x : Cartesian) :
    reflCLM !₂[x 0, x 1, 0] = !₂[(reflCLM x) 0, (reflCLM x) 1, 0] := by
  ext i; fin_cases i <;> simp [reflCLM_apply]

private theorem tubeVel_hess_per {L ν : ℝ} (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeHessianCLM L ν Cartesian u.1 (shiftCylinderClosure L x) =
      tubeHessianCLM L ν Cartesian u.1 x :=
  ContinuousLinearMap.ext fun v => ContinuousLinearMap.ext fun w => by
    rw [tubeHessianCLM_apply, tubeHessianCLM_apply]
    exact congrArg (fun f => f ![v, w]) (u.1.2.2 ⟨2, by decide⟩ x)

private theorem tubeVel_fderiv_per {L ν : ℝ} (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeFDerivCLM L 1 ν Cartesian u.1 (shiftCylinderClosure L x) =
      tubeFDerivCLM L 1 ν Cartesian u.1 x :=
  ContinuousLinearMap.ext fun v => by
    rw [tubeFDerivCLM_apply, tubeFDerivCLM_apply]
    exact congrArg (fun f => f (fun _ => v)) (u.1.2.2 ⟨1, by decide⟩ x)

private theorem tubePres_fderiv_per {L ν : ℝ} (p : TubePres L 1 ν) (x : ↥cylinderClosure) :
    tubeFDerivCLM L 0 ν ℝ p.1 (shiftCylinderClosure L x) =
      tubeFDerivCLM L 0 ν ℝ p.1 x :=
  ContinuousLinearMap.ext fun v => by
    rw [tubeFDerivCLM_apply, tubeFDerivCLM_apply]
    exact congrArg (fun f => f (fun _ => v)) (p.1.2.2 ⟨1, by decide⟩ x)

private def eval2Lin (v w : Cartesian) :
    (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
  (ContinuousLinearMap.apply ℝ Cartesian w).comp
    (ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) v)

@[simp]
private theorem eval2Lin_apply (v w : Cartesian)
    (H : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    eval2Lin v w H = H v w := rfl

private def tubeVelHessCLM (L ν : ℝ) :
    TubeVel L 2 ν →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :=
  (tubeHessianCLM L ν Cartesian).comp (Submodule.subtypeL (tubeVelSubmodule L 2 ν))

private def tubeVelFDerivCLM (L ν : ℝ) :
    TubeVel L 2 ν →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] Cartesian) :=
  (tubeFDerivCLM L 1 ν Cartesian).comp (Submodule.subtypeL (tubeVelSubmodule L 2 ν))

private def tubePresFDerivCLM (L ν : ℝ) :
    TubePres L 1 ν →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] ℝ) :=
  (tubeFDerivCLM L 0 ν ℝ).comp (Submodule.subtypeL (tubePresSubmodule L 1 ν))

private theorem tubeVelHessCLM_apply {L ν : ℝ} (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeVelHessCLM L ν u x = tubeHessianCLM L ν Cartesian u.1 x := rfl

private theorem tubeVelFDerivCLM_apply {L ν : ℝ} (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeVelFDerivCLM L ν u x = tubeFDerivCLM L 1 ν Cartesian u.1 x := rfl

private theorem tubePresFDerivCLM_apply {L ν : ℝ} (p : TubePres L 1 ν) (x : ↥cylinderClosure) :
    tubePresFDerivCLM L ν p x = tubeFDerivCLM L 0 ν ℝ p.1 x := rfl

/-- Transverse Laplacian `u ↦ ∂₀² u + ∂₁² u` as `TubeVel L 2 ν →L[ℝ] TubeVel L 0 ν`. -/
def lapPerpOp (L ν : ℝ) : TubeVel L 2 ν →L[ℝ] TubeVel L 0 ν :=
  let T : TubeVel L 2 ν →L[ℝ] CylinderHolder ν Cartesian :=
    (cylCompLeftCLM (eval2Lin e0 e0 + eval2Lin e1 e1)).comp (tubeVelHessCLM L ν)
  vel0OpOfCylCLM T
    (fun u x => by
      change tubeHessianCLM L ν Cartesian u.1 (shiftCylinderClosure L x) e0 e0 +
          tubeHessianCLM L ν Cartesian u.1 (shiftCylinderClosure L x) e1 e1 =
        tubeHessianCLM L ν Cartesian u.1 x e0 e0 + tubeHessianCLM L ν Cartesian u.1 x e1 e1
      rw [tubeVel_hess_per])
    (fun u x θ => by
      change tubeHessianCLM L ν Cartesian u.1 ⟨rotateCartesian θ x.1, _⟩ e0 e0 +
          tubeHessianCLM L ν Cartesian u.1 ⟨rotateCartesian θ x.1, _⟩ e1 e1 =
        rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1 x e0 e0 +
          tubeHessianCLM L ν Cartesian u.1 x e1 e1)
      have h0 := tubeVel_hess_rotate u x θ (rotateCartesian (-θ) e0) (rotateCartesian (-θ) e0)
      have h1 := tubeVel_hess_rotate u x θ (rotateCartesian (-θ) e1) (rotateCartesian (-θ) e1)
      rw [rotateCartesian_neg_apply] at h0 h1
      rw [h0, h1]
      have hadd : rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1 x
            (rotateCartesian (-θ) e0) (rotateCartesian (-θ) e0)) +
          rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1 x
            (rotateCartesian (-θ) e1) (rotateCartesian (-θ) e1)) =
        rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1 x
            (rotateCartesian (-θ) e0) (rotateCartesian (-θ) e0) +
          tubeHessianCLM L ν Cartesian u.1 x
            (rotateCartesian (-θ) e1) (rotateCartesian (-θ) e1)) :=
        ((rotCLM θ).map_add _ _).symm
      rw [hadd, rotateCartesian_neg_e0, rotateCartesian_neg_e1]
      congr 1
      set H := tubeHessianCLM L ν Cartesian u.1 x
      have h00 : H (Real.cos θ • e0 - Real.sin θ • e1) (Real.cos θ • e0 - Real.sin θ • e1) =
          (Real.cos θ ^ 2) • H e0 e0 - (Real.cos θ * Real.sin θ) • (H e0 e1 + H e1 e0) +
            (Real.sin θ ^ 2) • H e1 e1 := by
        simp only [map_sub, map_smul, sub_apply, smul_apply]
        module
      have h11 : H (Real.sin θ • e0 + Real.cos θ • e1) (Real.sin θ • e0 + Real.cos θ • e1) =
          (Real.sin θ ^ 2) • H e0 e0 + (Real.cos θ * Real.sin θ) • (H e0 e1 + H e1 e0) +
            (Real.cos θ ^ 2) • H e1 e1 := by
        simp only [map_add, map_smul, add_apply, smul_apply]
        module
      rw [h00, h11]
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      ext i
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (H e0 e0 i + H e1 e1 i) * hsc)
    (fun u x => by
      change tubeHessianCLM L ν Cartesian u.1 ⟨reflCLM x.1, _⟩ e0 e0 +
          tubeHessianCLM L ν Cartesian u.1 ⟨reflCLM x.1, _⟩ e1 e1 =
        reflCLM (tubeHessianCLM L ν Cartesian u.1 x e0 e0 +
          tubeHessianCLM L ν Cartesian u.1 x e1 e1)
      have h0 := tubeVel_hess_reflect u x e0 e0
      have h1 := tubeVel_hess_reflect u x (-e1) (-e1)
      rw [reflCLM_e0] at h0
      rw [map_neg, reflCLM_e1, neg_neg] at h1
      have hneg : tubeHessianCLM L ν Cartesian u.1 x (-e1) (-e1) =
          tubeHessianCLM L ν Cartesian u.1 x e1 e1 := by
        rw [(tubeHessianCLM L ν Cartesian u.1 x).map_neg, neg_apply,
          (tubeHessianCLM L ν Cartesian u.1 x e1).map_neg, neg_neg]
      rw [h0, h1, hneg, ← reflCLM.map_add])

@[simp]
theorem lapPerpOp_val {L ν : ℝ} (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeVal (lapPerpOp L ν u).1 x =
      tubeHessianCLM L ν Cartesian u.1 x (EuclideanSpace.single 0 1) (EuclideanSpace.single 0 1) +
        tubeHessianCLM L ν Cartesian u.1 x (EuclideanSpace.single 1 1) (EuclideanSpace.single 1 1) :=
  rfl

/-- Second axial derivative `u ↦ ∂₂² u` as `TubeVel L 2 ν →L[ℝ] TubeVel L 0 ν`. -/
def dz2VelOp (L ν : ℝ) : TubeVel L 2 ν →L[ℝ] TubeVel L 0 ν :=
  let T : TubeVel L 2 ν →L[ℝ] CylinderHolder ν Cartesian :=
    (cylCompLeftCLM (eval2Lin e2 e2)).comp (tubeVelHessCLM L ν)
  vel0OpOfCylCLM T
    (fun u x => by
      change tubeHessianCLM L ν Cartesian u.1 (shiftCylinderClosure L x) e2 e2 =
        tubeHessianCLM L ν Cartesian u.1 x e2 e2
      rw [tubeVel_hess_per])
    (fun u x θ => by
      change tubeHessianCLM L ν Cartesian u.1 ⟨rotateCartesian θ x.1, _⟩ e2 e2 =
        rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1 x e2 e2)
      have h := tubeVel_hess_rotate u x θ e2 e2
      rw [rotateCartesian_e2] at h
      exact h)
    (fun u x => by
      change tubeHessianCLM L ν Cartesian u.1 ⟨reflCLM x.1, _⟩ e2 e2 =
        reflCLM (tubeHessianCLM L ν Cartesian u.1 x e2 e2)
      have h := tubeVel_hess_reflect u x e2 e2
      rw [reflCLM_e2] at h
      exact h)

@[simp]
theorem dz2VelOp_val {L ν : ℝ} (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeVal (dz2VelOp L ν u).1 x =
      tubeHessianCLM L ν Cartesian u.1 x (EuclideanSpace.single 2 1) (EuclideanSpace.single 2 1) :=
  rfl

/-- Mixed radial-axial Hessian `u ↦ D²u(e₂, x⊥)` as `TubeVel L 2 ν →L[ℝ] TubeVel L 0 ν`. -/
def rDzHessOp (L ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) : TubeVel L 2 ν →L[ℝ] TubeVel L 0 ν :=
  let T : TubeVel L 2 ν →L[ℝ] CylinderHolder ν Cartesian :=
    (cylBilinCLM (σ := ν) (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian))).flip
      (perpCyl0 ν hν₀ hν₁) |>.comp
      ((cylCompLeftCLM (ContinuousLinearMap.apply ℝ (Cartesian →L[ℝ] Cartesian) e2)).comp
        (tubeVelHessCLM L ν))
  vel0OpOfCylCLM T
    (fun u x => by
      change tubeHessianCLM L ν Cartesian u.1 (shiftCylinderClosure L x) e2
          !₂[(shiftCylinderClosure L x).1 0, (shiftCylinderClosure L x).1 1, 0] =
        tubeHessianCLM L ν Cartesian u.1 x e2 !₂[x.1 0, x.1 1, 0]
      have hperp : !₂[(shiftCylinderClosure L x).1 0, (shiftCylinderClosure L x).1 1, 0] =
          !₂[x.1 0, x.1 1, 0] := by
        ext i; fin_cases i <;> simp [shiftCylinderClosure, axialShift]
      rw [tubeVel_hess_per, hperp])
    (fun u x θ => by
      change tubeHessianCLM L ν Cartesian u.1 ⟨rotateCartesian θ x.1, _⟩ e2
          !₂[(rotateCartesian θ x.1) 0, (rotateCartesian θ x.1) 1, 0] =
        rotateCartesian θ (tubeHessianCLM L ν Cartesian u.1 x e2 !₂[x.1 0, x.1 1, 0])
      have h := tubeVel_hess_rotate u x θ e2 !₂[x.1 0, x.1 1, 0]
      rw [rotateCartesian_e2, rotateCartesian_perp] at h
      exact h)
    (fun u x => by
      change tubeHessianCLM L ν Cartesian u.1 ⟨reflCLM x.1, _⟩ e2
          !₂[(reflCLM x.1) 0, (reflCLM x.1) 1, 0] =
        reflCLM (tubeHessianCLM L ν Cartesian u.1 x e2 !₂[x.1 0, x.1 1, 0])
      have h := tubeVel_hess_reflect u x e2 !₂[x.1 0, x.1 1, 0]
      rw [reflCLM_e2, reflCLM_perp] at h
      exact h)

@[simp]
theorem rDzHessOp_val {L ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeVal (rDzHessOp L ν hν₀ hν₁ u).1 x =
      tubeHessianCLM L ν Cartesian u.1 x (EuclideanSpace.single 2 1) !₂[x.1 0, x.1 1, 0] :=
  rfl

/-- Radial Euler derivative `u ↦ Du(x⊥)` as `TubeVel L 2 ν →L[ℝ] TubeVel L 0 ν`. -/
def rVelOp (L ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) : TubeVel L 2 ν →L[ℝ] TubeVel L 0 ν :=
  let T : TubeVel L 2 ν →L[ℝ] CylinderHolder ν Cartesian :=
    (cylBilinCLM (σ := ν) (ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian))).flip
      (perpCyl0 ν hν₀ hν₁) |>.comp (tubeVelFDerivCLM L ν)
  vel0OpOfCylCLM T
    (fun u x => by
      change tubeFDerivCLM L 1 ν Cartesian u.1 (shiftCylinderClosure L x)
          !₂[(shiftCylinderClosure L x).1 0, (shiftCylinderClosure L x).1 1, 0] =
        tubeFDerivCLM L 1 ν Cartesian u.1 x !₂[x.1 0, x.1 1, 0]
      have hperp : !₂[(shiftCylinderClosure L x).1 0, (shiftCylinderClosure L x).1 1, 0] =
          !₂[x.1 0, x.1 1, 0] := by
        ext i; fin_cases i <;> simp [shiftCylinderClosure, axialShift]
      rw [tubeVel_fderiv_per, hperp])
    (fun u x θ => by
      change tubeFDerivCLM L 1 ν Cartesian u.1 ⟨rotateCartesian θ x.1, _⟩
          !₂[(rotateCartesian θ x.1) 0, (rotateCartesian θ x.1) 1, 0] =
        rotateCartesian θ (tubeFDerivCLM L 1 ν Cartesian u.1 x !₂[x.1 0, x.1 1, 0])
      have h := tubeVel_fderiv_rotate u x θ !₂[x.1 0, x.1 1, 0]
      rw [rotateCartesian_perp] at h
      exact h)
    (fun u x => by
      change tubeFDerivCLM L 1 ν Cartesian u.1 ⟨reflCLM x.1, _⟩
          !₂[(reflCLM x.1) 0, (reflCLM x.1) 1, 0] =
        reflCLM (tubeFDerivCLM L 1 ν Cartesian u.1 x !₂[x.1 0, x.1 1, 0])
      have h := tubeVel_fderiv_reflect u x !₂[x.1 0, x.1 1, 0]
      rw [reflCLM_perp] at h
      exact h)

@[simp]
theorem rVelOp_val {L ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeVal (rVelOp L ν hν₀ hν₁ u).1 x =
      tubeFDerivCLM L 1 ν Cartesian u.1 x !₂[x.1 0, x.1 1, 0] :=
  rfl

private def rHessFirstBilin :
    (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) →L[ℝ]
      Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)

private def rHessSecondBilin :
    (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian →L[ℝ] Cartesian :=
  ContinuousLinearMap.id ℝ (Cartesian →L[ℝ] Cartesian)

private def rHessEvalFirst (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    CylinderHolder ν (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) →L[ℝ]
      CylinderHolder ν (Cartesian →L[ℝ] Cartesian) :=
  let B := cylBilinCLM (σ := ν) rHessFirstBilin
  { toFun := fun f => B f (perpCyl0 ν hν₀ hν₁)
    map_add' := fun f₁ f₂ => by rw [map_add, add_apply]
    map_smul' := fun r f => by rw [map_smul, smul_apply]; rfl
    cont :=
      (ContinuousLinearMap.apply ℝ (CylinderHolder ν (Cartesian →L[ℝ] Cartesian))
        (perpCyl0 ν hν₀ hν₁)).continuous.comp B.continuous }

private def rHessEvalSecond (ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    CylinderHolder ν (Cartesian →L[ℝ] Cartesian) →L[ℝ] CylinderHolder ν Cartesian :=
  (cylBilinCLM (σ := ν) rHessSecondBilin).flip (perpCyl0 ν hν₀ hν₁)

private def rHessBase (L ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    TubeVel L 2 ν →L[ℝ] CylinderHolder ν Cartesian :=
  (rHessEvalSecond ν hν₀ hν₁).comp
    ((rHessEvalFirst ν hν₀ hν₁).comp (tubeVelHessCLM L ν))

private theorem rHessBase_apply {L ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    rHessBase L ν hν₀ hν₁ u x =
      tubeHessianCLM L ν Cartesian u.1 x !₂[x.1 0, x.1 1, 0] !₂[x.1 0, x.1 1, 0] := by
  dsimp [rHessBase, rHessEvalSecond, rHessEvalFirst]
  rfl

/-- Second radial Euler derivative `u ↦ D²u(x⊥, x⊥)` as `TubeVel L 2 ν →L[ℝ] TubeVel L 0 ν`. -/
def rHessOp (L ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) : TubeVel L 2 ν →L[ℝ] TubeVel L 0 ν :=
  vel0OpOfCylCLM (rHessBase L ν hν₀ hν₁)
    (fun u x => by
      rw [rHessBase_apply, rHessBase_apply]
      have hperp : !₂[(shiftCylinderClosure L x).1 0, (shiftCylinderClosure L x).1 1, 0] =
          !₂[x.1 0, x.1 1, 0] := by
        ext i; fin_cases i <;> simp [shiftCylinderClosure, axialShift]
      rw [tubeVel_hess_per, hperp])
    (fun u x θ => by
      rw [rHessBase_apply, rHessBase_apply]
      have h := tubeVel_hess_rotate u x θ !₂[x.1 0, x.1 1, 0] !₂[x.1 0, x.1 1, 0]
      rw [rotateCartesian_perp] at h
      exact h)
    (fun u x => by
      rw [rHessBase_apply, rHessBase_apply]
      have h := tubeVel_hess_reflect u x !₂[x.1 0, x.1 1, 0] !₂[x.1 0, x.1 1, 0]
      rw [reflCLM_perp] at h
      exact h)

@[simp]
theorem rHessOp_val {L ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeVal (rHessOp L ν hν₀ hν₁ u).1 x =
      tubeHessianCLM L ν Cartesian u.1 x !₂[x.1 0, x.1 1, 0] !₂[x.1 0, x.1 1, 0] := by
  dsimp [rHessOp]
  rw [vel0OpOfCylCLM_val, rHessBase_apply]

private def gradPerpLin : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    { toFun := fun L => !₂[L e0, L e1, 0]
      map_add' := fun L₁ L₂ => by ext i; fin_cases i <;> simp
      map_smul' := fun r L => by ext i; fin_cases i <;> simp }
    2
    (fun L => by
      change ‖(!₂[L e0, L e1, 0] : Cartesian)‖ ≤ 2 * ‖L‖
      have h0 : |L e0| ≤ ‖L‖ := by
        have h := L.le_opNorm e0
        have he0 : ‖e0‖ = 1 := by simp [e0, PiLp.norm_single]
        rw [he0, mul_one, Real.norm_eq_abs] at h; exact h
      have h1 : |L e1| ≤ ‖L‖ := by
        have h := L.le_opNorm e1
        have he1 : ‖e1‖ = 1 := by simp [e1, PiLp.norm_single]
        rw [he1, mul_one, Real.norm_eq_abs] at h; exact h
      have h0sq : L e0 ^ 2 ≤ ‖L‖ ^ 2 := by nlinarith [abs_le.mp h0, norm_nonneg L]
      have h1sq : L e1 ^ 2 ≤ ‖L‖ ^ 2 := by nlinarith [abs_le.mp h1, norm_nonneg L]
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (by
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zero_pow two_ne_zero,
          add_zero]
        nlinarith [norm_nonneg L]))

/-- Transverse gradient `p ↦ !₂[∂₀ p, ∂₁ p, 0]` as `TubePres L 1 ν →L[ℝ] TubeVel L 0 ν`. -/
def gradPerpOp (L ν : ℝ) : TubePres L 1 ν →L[ℝ] TubeVel L 0 ν :=
  let T : TubePres L 1 ν →L[ℝ] CylinderHolder ν Cartesian :=
    (cylCompLeftCLM gradPerpLin).comp (tubePresFDerivCLM L ν)
  vel0OpOfCylCLM T
    (fun p x => by
      change !₂[tubeFDerivCLM L 0 ν ℝ p.1 (shiftCylinderClosure L x) e0,
          tubeFDerivCLM L 0 ν ℝ p.1 (shiftCylinderClosure L x) e1, 0] =
        !₂[tubeFDerivCLM L 0 ν ℝ p.1 x e0, tubeFDerivCLM L 0 ν ℝ p.1 x e1, 0]
      rw [tubePres_fderiv_per])
    (fun p x θ => by
      change !₂[tubeFDerivCLM L 0 ν ℝ p.1 ⟨rotateCartesian θ x.1, _⟩ e0,
          tubeFDerivCLM L 0 ν ℝ p.1 ⟨rotateCartesian θ x.1, _⟩ e1, 0] =
        rotateCartesian θ !₂[tubeFDerivCLM L 0 ν ℝ p.1 x e0,
          tubeFDerivCLM L 0 ν ℝ p.1 x e1, 0]
      have h0 := tubePres_fderiv_rotate p x θ (rotateCartesian (-θ) e0)
      have h1 := tubePres_fderiv_rotate p x θ (rotateCartesian (-θ) e1)
      rw [rotateCartesian_neg_apply] at h0 h1
      rw [h0, h1, rotateCartesian_neg_e0, rotateCartesian_neg_e1, map_sub, map_add, map_smul,
        map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ext i; fin_cases i <;> (simp [rotateCartesian]; try ring))
    (fun p x => by
      change !₂[tubeFDerivCLM L 0 ν ℝ p.1 ⟨reflCLM x.1, _⟩ e0,
          tubeFDerivCLM L 0 ν ℝ p.1 ⟨reflCLM x.1, _⟩ e1, 0] =
        reflCLM !₂[tubeFDerivCLM L 0 ν ℝ p.1 x e0, tubeFDerivCLM L 0 ν ℝ p.1 x e1, 0]
      have h0 := tubePres_fderiv_reflect p x e0
      have h1 := tubePres_fderiv_reflect p x (-e1)
      rw [reflCLM_e0] at h0
      rw [map_neg, reflCLM_e1, neg_neg] at h1
      rw [h0, h1, map_neg]
      ext i; fin_cases i <;> simp [reflCLM_apply])

@[simp]
theorem gradPerpOp_val {L ν : ℝ} (p : TubePres L 1 ν) (x : ↥cylinderClosure) :
    tubeVal (gradPerpOp L ν p).1 x =
      !₂[tubeFDerivCLM L 0 ν ℝ p.1 x (EuclideanSpace.single 0 1),
        tubeFDerivCLM L 0 ν ℝ p.1 x (EuclideanSpace.single 1 1), 0] :=
  rfl

/-- Axial pressure gradient `p ↦ (∂₂ p) e₂` as `TubePres L 1 ν →L[ℝ] TubeVel L 0 ν`. -/
def dzGradAxialOp (L ν : ℝ) : TubePres L 1 ν →L[ℝ] TubeVel L 0 ν :=
  let toAxial : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian :=
    ContinuousLinearMap.smulRight (ContinuousLinearMap.apply ℝ ℝ e2) e2
  let T : TubePres L 1 ν →L[ℝ] CylinderHolder ν Cartesian :=
    (cylCompLeftCLM toAxial).comp (tubePresFDerivCLM L ν)
  vel0OpOfCylCLM T
    (fun p x => by
      change tubeFDerivCLM L 0 ν ℝ p.1 (shiftCylinderClosure L x) e2 • e2 =
        tubeFDerivCLM L 0 ν ℝ p.1 x e2 • e2
      rw [tubePres_fderiv_per])
    (fun p x θ => by
      change tubeFDerivCLM L 0 ν ℝ p.1 ⟨rotateCartesian θ x.1, _⟩ e2 • e2 =
        rotateCartesian θ (tubeFDerivCLM L 0 ν ℝ p.1 x e2 • e2)
      have h := tubePres_fderiv_rotate p x θ e2
      rw [rotateCartesian_e2] at h
      rw [h]
      exact (rotCLM θ).map_smul _ e2 |>.trans (by rw [rotCLM_apply, rotateCartesian_e2]) |>.symm)
    (fun p x => by
      change tubeFDerivCLM L 0 ν ℝ p.1 ⟨reflCLM x.1, _⟩ e2 • e2 =
        reflCLM (tubeFDerivCLM L 0 ν ℝ p.1 x e2 • e2)
      have h := tubePres_fderiv_reflect p x e2
      rw [reflCLM_e2] at h
      rw [h]
      exact (reflCLM.map_smul _ e2).trans (by rw [reflCLM_e2]) |>.symm)

@[simp]
theorem dzGradAxialOp_val {L ν : ℝ} (p : TubePres L 1 ν) (x : ↥cylinderClosure) :
    tubeVal (dzGradAxialOp L ν p).1 x =
      tubeFDerivCLM L 0 ν ℝ p.1 x (EuclideanSpace.single 2 1) • EuclideanSpace.single 2 1 :=
  rfl

private def evalAxialBilin : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous₂
    { toFun := fun L =>
        { toFun := fun v => L v • e2
          map_add' := fun v₁ v₂ => by rw [map_add, add_smul]
          map_smul' := fun r v => by rw [map_smul, smul_eq_mul, mul_smul, RingHom.id_apply] }
      map_add' := fun L₁ L₂ => LinearMap.ext fun v => by simp [add_smul]
      map_smul' := fun r L => LinearMap.ext fun v => by
        simp [smul_apply, smul_eq_mul, mul_smul] }
    1
    (fun L v => by
      rw [one_mul]
      change ‖L v • e2‖ ≤ ‖L‖ * ‖v‖
      have he2 : ‖e2‖ = 1 := by simp [e2, PiLp.norm_single]
      rw [norm_smul, he2, mul_one, Real.norm_eq_abs]
      exact L.le_opNorm v)

/-- Radial-Euler pressure gradient `p ↦ Dp(x⊥) e₂` as `TubePres L 1 ν →L[ℝ] TubeVel L 0 ν`. -/
def rGradAxialOp (L ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) : TubePres L 1 ν →L[ℝ] TubeVel L 0 ν :=
  let T : TubePres L 1 ν →L[ℝ] CylinderHolder ν Cartesian :=
    (cylBilinCLM (σ := ν) evalAxialBilin).flip (perpCyl0 ν hν₀ hν₁) |>.comp
      (tubePresFDerivCLM L ν)
  vel0OpOfCylCLM T
    (fun p x => by
      change tubeFDerivCLM L 0 ν ℝ p.1 (shiftCylinderClosure L x)
          !₂[(shiftCylinderClosure L x).1 0, (shiftCylinderClosure L x).1 1, 0] • e2 =
        tubeFDerivCLM L 0 ν ℝ p.1 x !₂[x.1 0, x.1 1, 0] • e2
      have hperp : !₂[(shiftCylinderClosure L x).1 0, (shiftCylinderClosure L x).1 1, 0] =
          !₂[x.1 0, x.1 1, 0] := by
        ext i; fin_cases i <;> simp [shiftCylinderClosure, axialShift]
      rw [tubePres_fderiv_per, hperp])
    (fun p x θ => by
      change tubeFDerivCLM L 0 ν ℝ p.1 ⟨rotateCartesian θ x.1, _⟩
          !₂[(rotateCartesian θ x.1) 0, (rotateCartesian θ x.1) 1, 0] • e2 =
        rotateCartesian θ (tubeFDerivCLM L 0 ν ℝ p.1 x !₂[x.1 0, x.1 1, 0] • e2)
      have h := tubePres_fderiv_rotate p x θ !₂[x.1 0, x.1 1, 0]
      rw [rotateCartesian_perp] at h
      rw [h]
      exact ((rotCLM θ).map_smul _ e2).trans (by rw [rotCLM_apply, rotateCartesian_e2]) |>.symm)
    (fun p x => by
      change tubeFDerivCLM L 0 ν ℝ p.1 ⟨reflCLM x.1, _⟩
          !₂[(reflCLM x.1) 0, (reflCLM x.1) 1, 0] • e2 =
        reflCLM (tubeFDerivCLM L 0 ν ℝ p.1 x !₂[x.1 0, x.1 1, 0] • e2)
      have h := tubePres_fderiv_reflect p x !₂[x.1 0, x.1 1, 0]
      rw [reflCLM_perp] at h
      rw [h]
      exact (reflCLM.map_smul _ e2).trans (by rw [reflCLM_e2]) |>.symm)

@[simp]
theorem rGradAxialOp_val {L ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (p : TubePres L 1 ν) (x : ↥cylinderClosure) :
    tubeVal (rGradAxialOp L ν hν₀ hν₁ p).1 x =
      tubeFDerivCLM L 0 ν ℝ p.1 x !₂[x.1 0, x.1 1, 0] • EuclideanSpace.single 2 1 :=
  rfl

private def divPerpLin : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
  matEntryCLM 0 0 + matEntryCLM 1 1

/-- Transverse divergence `u ↦ ∂₀ u₀ + ∂₁ u₁` as `TubeVel L 2 ν →L[ℝ] TubePres L 1 ν`. -/
def divPerpOp (L ν : ℝ) : TubeVel L 2 ν →L[ℝ] TubePres L 1 ν :=
  let T : TubeVel L 2 ν →L[ℝ] TubeJetTuple L 1 ν ℝ :=
    (tubeJetCompLeftCLM L 1 ν divPerpLin).comp
      ((tubeDerivCLM L 1 ν Cartesian).comp (Submodule.subtypeL (tubeVelSubmodule L 2 ν)))
  pres1OpOfTubeCLM T
    (fun u x θ => by
      change (tubeFDerivCLM L 1 ν Cartesian u.1 ⟨rotateCartesian θ x.1, _⟩ e0) 0 +
          (tubeFDerivCLM L 1 ν Cartesian u.1 ⟨rotateCartesian θ x.1, _⟩ e1) 1 =
        (tubeFDerivCLM L 1 ν Cartesian u.1 x e0) 0 +
          (tubeFDerivCLM L 1 ν Cartesian u.1 x e1) 1
      have h0 := tubeVel_fderiv_rotate u x θ (rotateCartesian (-θ) e0)
      have h1 := tubeVel_fderiv_rotate u x θ (rotateCartesian (-θ) e1)
      rw [rotateCartesian_neg_apply] at h0 h1
      rw [h0, h1, rotateCartesian_neg_e0, rotateCartesian_neg_e1, map_sub, map_add, map_smul,
        map_smul, map_smul, map_smul]
      set A := tubeFDerivCLM L 1 ν Cartesian u.1 x
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      simp only [rotateCartesian, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination (A e0 0 + A e1 1) * hsc)
    (fun u x => by
      change (tubeFDerivCLM L 1 ν Cartesian u.1 ⟨reflCLM x.1, _⟩ e0) 0 +
          (tubeFDerivCLM L 1 ν Cartesian u.1 ⟨reflCLM x.1, _⟩ e1) 1 =
        (tubeFDerivCLM L 1 ν Cartesian u.1 x e0) 0 +
          (tubeFDerivCLM L 1 ν Cartesian u.1 x e1) 1
      have h0 := tubeVel_fderiv_reflect u x e0
      have h1 := tubeVel_fderiv_reflect u x (-e1)
      rw [reflCLM_e0] at h0
      rw [map_neg, reflCLM_e1, neg_neg] at h1
      rw [h0, h1, map_neg, reflCLM.map_neg, PiLp.neg_apply]
      simp [reflCLM_apply])

@[simp]
theorem divPerpOp_val {L ν : ℝ} (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeVal (divPerpOp L ν u).1 x =
      (tubeFDerivCLM L 1 ν Cartesian u.1 x (EuclideanSpace.single 0 1)) 0 +
        (tubeFDerivCLM L 1 ν Cartesian u.1 x (EuclideanSpace.single 1 1)) 1 := by
  change divPerpLin (tubeVal (tubeDerivCLM L 1 ν Cartesian u.1) x) = _
  dsimp [divPerpLin]
  rw [add_apply, matEntryCLM_apply, matEntryCLM_apply,
    tubeDerivCLM_val, tubeDerivCLM_val]

/-- Axial divergence term `u ↦ ∂₂ u₂` as `TubeVel L 2 ν →L[ℝ] TubePres L 1 ν`. -/
def dzDivOp (L ν : ℝ) : TubeVel L 2 ν →L[ℝ] TubePres L 1 ν :=
  let T : TubeVel L 2 ν →L[ℝ] TubeJetTuple L 1 ν ℝ :=
    (tubeJetCompLeftCLM L 1 ν (matEntryCLM 2 2)).comp
      ((tubeDerivCLM L 1 ν Cartesian).comp (Submodule.subtypeL (tubeVelSubmodule L 2 ν)))
  pres1OpOfTubeCLM T
    (fun u x θ => by
      change (tubeFDerivCLM L 1 ν Cartesian u.1 ⟨rotateCartesian θ x.1, _⟩ e2) 2 =
        (tubeFDerivCLM L 1 ν Cartesian u.1 x e2) 2
      have h := tubeVel_fderiv_rotate u x θ e2
      rw [rotateCartesian_e2] at h
      rw [h]
      rfl)
    (fun u x => by
      change (tubeFDerivCLM L 1 ν Cartesian u.1 ⟨reflCLM x.1, _⟩ e2) 2 =
        (tubeFDerivCLM L 1 ν Cartesian u.1 x e2) 2
      have h := tubeVel_fderiv_reflect u x e2
      rw [reflCLM_e2] at h
      rw [h]
      rfl)

@[simp]
theorem dzDivOp_val {L ν : ℝ} (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeVal (dzDivOp L ν u).1 x =
      (tubeFDerivCLM L 1 ν Cartesian u.1 x (EuclideanSpace.single 2 1)) 2 := by
  change matEntryCLM 2 2 (tubeVal (tubeDerivCLM L 1 ν Cartesian u.1) x) = _
  rw [matEntryCLM_apply, tubeDerivCLM_val]

private def rDivBase (L ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    TubeVel L 2 ν →L[ℝ] TubeJetTuple L 1 ν ℝ :=
  let d02 : TubeVel L 2 ν →L[ℝ] TubeJetTuple L 1 ν ℝ :=
    (tubeJetCompLeftCLM L 1 ν (matEntryCLM 0 2)).comp
      ((tubeDerivCLM L 1 ν Cartesian).comp (Submodule.subtypeL (tubeVelSubmodule L 2 ν)))
  let d12 : TubeVel L 2 ν →L[ℝ] TubeJetTuple L 1 ν ℝ :=
    (tubeJetCompLeftCLM L 1 ν (matEntryCLM 1 2)).comp
      ((tubeDerivCLM L 1 ν Cartesian).comp (Submodule.subtypeL (tubeVelSubmodule L 2 ν)))
  (tubeJet1BilinCLM L ν (ContinuousLinearMap.mul ℝ ℝ) (coordTubeJet1 L ν hν₀ hν₁ 0)).comp d02 +
    (tubeJet1BilinCLM L ν (ContinuousLinearMap.mul ℝ ℝ) (coordTubeJet1 L ν hν₀ hν₁ 1)).comp d12

private theorem rDivBase_val {L ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (u : TubeVel L 2 ν) (y : ↥cylinderClosure) :
    tubeVal (rDivBase L ν hν₀ hν₁ u) y =
      y.1 0 * (tubeFDerivCLM L 1 ν Cartesian u.1 y e0) 2 +
        y.1 1 * (tubeFDerivCLM L 1 ν Cartesian u.1 y e1) 2 := by
  dsimp [rDivBase]
  rw [add_apply, ← tubeValueCLM_apply, map_add, CylinderHolder.coe_add,
    Pi.add_apply, tubeValueCLM_apply, tubeValueCLM_apply]
  simp only [ContinuousLinearMap.comp_apply, tubeJet1BilinCLM_val, ContinuousLinearMap.mul_apply',
    coordTubeJet1_val, tubeJetCompLeftCLM_val, matEntryCLM_apply, Submodule.coe_subtypeL,
    Submodule.subtype_apply, tubeDerivCLM_val]
  rfl

private theorem rDivBase_val_perp {L ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (u : TubeVel L 2 ν) (y : ↥cylinderClosure) :
    tubeVal (rDivBase L ν hν₀ hν₁ u) y =
      (tubeFDerivCLM L 1 ν Cartesian u.1 y !₂[y.1 0, y.1 1, 0]) 2 := by
  rw [rDivBase_val]
  have hlin : !₂[y.1 0, y.1 1, 0] = y.1 0 • e0 + y.1 1 • e1 := by
    ext i; fin_cases i <;> simp [e0, e1]
  rw [hlin, map_add, map_smul, map_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
    smul_eq_mul, smul_eq_mul]

/-- Radial-Euler axial divergence term `u ↦ x₀ ∂₀ u₂ + x₁ ∂₁ u₂` as `TubeVel L 2 ν →L[ℝ] TubePres L 1 ν`. -/
def rDivOp (L ν : ℝ) (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) : TubeVel L 2 ν →L[ℝ] TubePres L 1 ν :=
  pres1OpOfTubeCLM (rDivBase L ν hν₀ hν₁)
    (fun u x θ => by
      rw [rDivBase_val_perp, rDivBase_val_perp]
      have hr := tubeVel_fderiv_rotate u x θ !₂[x.1 0, x.1 1, 0]
      rw [rotateCartesian_perp] at hr
      rw [hr]
      rfl)
    (fun u x => by
      rw [rDivBase_val_perp, rDivBase_val_perp]
      have hr := tubeVel_fderiv_reflect u x !₂[x.1 0, x.1 1, 0]
      rw [reflCLM_perp] at hr
      rw [hr]
      rfl)

@[simp]
theorem rDivOp_val {L ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (u : TubeVel L 2 ν) (x : ↥cylinderClosure) :
    tubeVal (rDivOp L ν hν₀ hν₁ u).1 x =
      x.1 0 * (tubeFDerivCLM L 1 ν Cartesian u.1 x (EuclideanSpace.single 0 1)) 2 +
        x.1 1 * (tubeFDerivCLM L 1 ν Cartesian u.1 x (EuclideanSpace.single 1 1)) 2 := by
  change tubeVal (rDivBase L ν hν₀ hν₁ u) x = _
  rw [rDivBase_val]
  rfl

end TubeDifferentialOps

end DropFormation.Manuscript.S07.Prop01PullbackSpaces
