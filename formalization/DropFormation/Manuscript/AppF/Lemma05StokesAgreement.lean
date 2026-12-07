import DropFormation.Definitions.AxisymmetricDivergence
import DropFormation.Definitions.Stokes
import DropFormation.Definitions.Evolution
import DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
import DropFormation.Manuscript.AppC.Prop01GraphBoundary
import DropFormation.Manuscript.AppC.Prop01GraphChange
import DropFormation.Manuscript.S02.Prop01Slab
import DropFormation.Manuscript.S07.Lemma02Core
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma02HolderBridge
import DropFormation.Manuscript.S07.Lemma02Statement
import DropFormation.Manuscript.AppF.Lemma05TubeAlgebra

/-!
# Classical Stokes agreement and closed-tube regularity for Lemma F.5

Bridges `ClassicalStokes η γ h u p` to the augmented Stokes inverse
`S07.Lemma02Statement.statement` via the capillary wall load
`capillaryLoad γ h`:

1. Any `h : HolderProfile L (k + 2) ν` (`0 < h`) yields
   `HasWallHolder L h k ν (capillaryLoad γ h)` and
   `VelocityO2EquivariantOn (surface h) (capillaryLoad γ h)`.
2. Testing `stress_ibp_on_fundamentalTube` against the constant axial vector
   `e₂` proves `ℓ = 0` for `IsAugmentedStokesSolution η h 0 0 (capillaryLoad γ h) 0 u p ℓ`.
3. Combining with `S07.Lemma02.classicalAgreement_of_inputs` yields
   `HasClosedTubeHolder L h (m + 2) ν u ∧ HasClosedTubeHolder L h (m + 1) ν p`
   for every classical solution of `ClassicalStokes η γ h u p`.
-/

namespace DropFormation.Manuscript.AppF.Lemma05StokesAgreement

open ContinuousLinearMap Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology
open AppA.Lemma05ClosedPatchAlgebra AppA.Lemma05Statement AppC.Lemma02Stress
  AppC.Prop01GraphBoundary AppC.Prop01GraphChange
open S02.Prop01Slab S07.Lemma02ClassicalWeak S07.Lemma02HolderBridge S07.Lemma02Statement
open Lemma05TubeAlgebra

noncomputable section

section PeriodicityAndCapillary

theorem periodic_add_zsmul {L : ℝ} {F : Type*} (f : ℝ → F) (hf : Function.Periodic f L)
    (x : ℝ) (k : ℤ) : f (x + k • L) = f x := by
  have hNat (n : ℕ) (y : ℝ) : f (y + n • L) = f y := by
    induction n generalizing y with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul', ← add_assoc, ih (y + L), hf y]
  by_cases hk0 : 0 ≤ k
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk0
    simpa [natCast_zsmul] using hNat n x
  · have hkNeg : 0 ≤ -k := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hkNeg
    have hSum : (x + k • L) + n • L = x := by
      have hkEq : k = -(n : ℤ) := by omega
      rw [hkEq, neg_zsmul, natCast_zsmul]
      ring
    conv_rhs => rw [← hSum]
    exact (hNat n (x + k • L)).symm

theorem periodic_out_eq {L : ℝ} {F : Type*} (f : ℝ → F) (hf : Function.Periodic f L)
    (z : ℝ) : f (Quotient.out (z : AddCircle L)) = f z := by
  let z₀ := Quotient.out (z : AddCircle L)
  have hq : (z₀ : AddCircle L) = (z : AddCircle L) := Quotient.out_eq (z : AddCircle L)
  have hDiff : -z₀ + z ∈ AddSubgroup.zmultiples L := QuotientAddGroup.eq.mp hq
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hDiff
  have hz : z = z₀ + k • L := by
    rw [zsmul_eq_mul] at hk ⊢
    linarith
  conv_rhs => rw [hz]
  exact (periodic_add_zsmul f hf z₀ k).symm

/-- Capillary wall traction vector on the periodic surface, defined via the canonical
representative of the axial `AddCircle L` coordinate and periodic by `curvature_periodic`
and `outwardNormal_periodic`. -/
def capillaryLoad {L : ℝ} (γ : ℝ) (h : AddCircle L → ℝ) : PeriodicSpace L → Cartesian :=
  fun q => (-γ * curvature h (Quotient.out q.2)) • outwardNormal h q.1 (Quotient.out q.2)

theorem liftField_capillaryLoad {L : ℝ} (γ : ℝ) (h : AddCircle L → ℝ) (x : Cartesian) :
    liftField L (capillaryLoad γ h) x =
      (-γ * curvature h (x 2)) • outwardNormal h (periodicProjection L x).1 (x 2) := by
  change (-γ * curvature h (Quotient.out (x 2 : AddCircle L))) •
      outwardNormal h (periodicProjection L x).1 (Quotient.out (x 2 : AddCircle L)) = _
  rw [periodic_out_eq (curvature h) (curvature_periodic h) (x 2),
    periodic_out_eq (outwardNormal h (periodicProjection L x).1)
      (outwardNormal_periodic h (periodicProjection L x).1) (x 2)]

theorem wallPullback_capillaryLoad {L : ℝ} (γ : ℝ) (h : AddCircle L → ℝ)
    (hp : ∀ z, 0 < h z) (p : ℝ × ℝ) :
    wallPullback L h (capillaryLoad γ h) p =
      (-γ * curvature h p.2) • wallNormal (liftCircle L h) p.1 p.2 := by
  change liftField L (capillaryLoad γ h) (wallParam (liftCircle L h) p.1 p.2) = _
  rw [liftField_capillaryLoad]
  have hz : (wallParam (liftCircle L h) p.1 p.2) 2 = p.2 := rfl
  have hhPos : 0 < liftCircle L h p.2 := hp (p.2 : AddCircle L)
  have hN : outwardNormal h (periodicProjection L (wallParam (liftCircle L h) p.1 p.2)).1 p.2 =
      wallNormal (liftCircle L h) p.1 p.2 := by
    ext i
    fin_cases i
    · change (liftCircle L h p.2 * Real.cos p.1 / liftCircle L h p.2) /
          Real.sqrt (1 + deriv (liftCircle L h) p.2 ^ 2) =
        Real.cos p.1 / normalFactor (liftCircle L h) p.2
      rw [mul_div_cancel_left₀ _ hhPos.ne', normalFactor]
    · change (liftCircle L h p.2 * Real.sin p.1 / liftCircle L h p.2) /
          Real.sqrt (1 + deriv (liftCircle L h) p.2 ^ 2) =
        Real.sin p.1 / normalFactor (liftCircle L h) p.2
      rw [mul_div_cancel_left₀ _ hhPos.ne', normalFactor]
    · rfl
  rw [hz, hN]

theorem velocityO2EquivariantOn_capillaryLoad {L : ℝ} (γ : ℝ) (h : AddCircle L → ℝ) :
    VelocityO2EquivariantOn (surface h) (capillaryLoad γ h) := by
  intro q _
  refine ⟨fun θ => ?_, ?_⟩
  · change (-γ * curvature h (Quotient.out q.2)) •
        outwardNormal h (rotateTransverse θ q.1) (Quotient.out q.2) =
      rotateCartesian θ ((-γ * curvature h (Quotient.out q.2)) •
        outwardNormal h q.1 (Quotient.out q.2))
    ext i
    fin_cases i <;>
      simp [outwardNormal, rotateTransverse, rotateCartesian] <;> ring
  · change (-γ * curvature h (Quotient.out q.2)) •
        outwardNormal h (WithLp.toLp 2 ![q.1 0, -q.1 1]) (Quotient.out q.2) =
      WithLp.toLp 2 ![
        ((-γ * curvature h (Quotient.out q.2)) • outwardNormal h q.1 (Quotient.out q.2)) 0,
        -((-γ * curvature h (Quotient.out q.2)) • outwardNormal h q.1 (Quotient.out q.2)) 1,
        ((-γ * curvature h (Quotient.out q.2)) • outwardNormal h q.1 (Quotient.out q.2)) 2]
    ext i
    fin_cases i
    · simp [outwardNormal]
    · simp [outwardNormal]; ring
    · simp [outwardNormal]

end PeriodicityAndCapillary

section SymmetryConversion

private theorem rotateTransverse_norm (θ : ℝ) (y : Transverse) :
    ‖rotateTransverse θ y‖ = ‖y‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  change (Real.cos θ * y 0 - Real.sin θ * y 1) ^ 2 +
      (Real.sin θ * y 0 + Real.cos θ * y 1) ^ 2 = y 0 ^ 2 + y 1 ^ 2
  have hId := Real.sin_sq_add_cos_sq θ
  nlinarith [sq_nonneg (y 0), sq_nonneg (y 1)]

private theorem rotateTransverse_neg_cancel (θ : ℝ) (y : Transverse) :
    rotateTransverse (-θ) (rotateTransverse θ y) = y := by
  ext i
  fin_cases i
  · change Real.cos (-θ) * (Real.cos θ * y 0 - Real.sin θ * y 1) -
        Real.sin (-θ) * (Real.sin θ * y 0 + Real.cos θ * y 1) = y 0
    rw [Real.cos_neg, Real.sin_neg]
    have hId := Real.sin_sq_add_cos_sq θ
    linear_combination (y 0) * hId
  · change Real.sin (-θ) * (Real.cos θ * y 0 - Real.sin θ * y 1) +
        Real.cos (-θ) * (Real.sin θ * y 0 + Real.cos θ * y 1) = y 1
    rw [Real.cos_neg, Real.sin_neg]
    have hId := Real.sin_sq_add_cos_sq θ
    linear_combination (y 1) * hId

theorem axisymmetricOn_of_velocityO2EquivariantOn {L : ℝ} {s : Set (PeriodicSpace L)}
    {u : Velocity L} (hu : VelocityO2EquivariantOn s u) : AxisymmetricOn s u :=
  fun x hx θ => (hu x hx).1 θ

theorem swirlFreeOn_of_velocityO2EquivariantOn {L : ℝ} {h : AddCircle L → ℝ}
    {u : Velocity L} (hu : VelocityO2EquivariantOn (closure (tube h)) u) :
    SwirlFreeOn (closure (tube h)) u := by
  intro x hx
  obtain ⟨θ, hθ⟩ := exists_rotateTransverse_meridian x.1
  let y1 : Transverse := WithLp.toLp 2 ![‖x.1‖, 0]
  let y : PeriodicSpace L := (y1, x.2)
  let rotNeg : PeriodicSpace L → PeriodicSpace L := fun p => (rotateTransverse (-θ) p.1, p.2)
  have hRotCont : Continuous rotNeg :=
    Continuous.prodMk
      ((PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).comp (continuous_pi fun i => by
        fin_cases i
        · exact (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).sub
            (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp continuous_fst))
        · exact (continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_fst)).add
            (continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp continuous_fst))))
      continuous_snd
  have hMapsTube : MapsTo rotNeg (tube h) (tube h) := fun p hp => by
    change ‖rotateTransverse (-θ) p.1‖ < h p.2
    rw [rotateTransverse_norm]
    exact hp
  have hRotX : rotNeg x = y := by
    ext i
    · change (rotateTransverse (-θ) x.1) i = y1 i
      rw [← hθ, rotateTransverse_neg_cancel]
    · rfl
  have hy : y ∈ closure (tube h) := by
    rw [← hRotX]
    exact closure_mono hMapsTube.image_subset (hRotCont.continuousOn.image_closure (mem_image_of_mem _ hx))
  have hReflY : WithLp.toLp 2 ![y.1 0, -(y.1 1)] = y.1 := by
    ext i
    fin_cases i <;> simp [y, y1]
  have huY1_eq := (hu y hy).2
  change u (WithLp.toLp 2 ![y.1 0, -(y.1 1)], y.2) =
    WithLp.toLp 2 ![u y 0, -(u y 1), u y 2] at huY1_eq
  rw [hReflY] at huY1_eq
  have huY1_zero : u y 1 = 0 := by
    have h1 := congrArg (fun v : Cartesian => v 1) huY1_eq
    simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
    linarith
  have hxEqRot : x = (rotateTransverse θ y.1, y.2) := by
    ext i
    · exact congrArg (fun v : Transverse => v i) hθ.symm
    · rfl
  have huX : u x = rotateCartesian θ (u y) := by
    conv_lhs => rw [hxEqRot]
    exact (hu y hy).1 θ
  have hx0 : x.1 0 = Real.cos θ * ‖x.1‖ := by
    have h0 := congrArg (fun v : Transverse => v 0) hθ.symm
    simpa [rotateTransverse] using h0
  have hx1 : x.1 1 = Real.sin θ * ‖x.1‖ := by
    have h1 := congrArg (fun v : Transverse => v 1) hθ.symm
    simpa [rotateTransverse] using h1
  have hu0 : u x 0 = Real.cos θ * u y 0 := by
    have h0 := congrArg (fun v : Cartesian => v 0) huX
    simpa [rotateCartesian, huY1_zero] using h0
  have hu1 : u x 1 = Real.sin θ * u y 0 := by
    have h1 := congrArg (fun v : Cartesian => v 1) huX
    simpa [rotateCartesian, huY1_zero] using h1
  rw [hx0, hx1, hu0, hu1]
  ring

end SymmetryConversion

section ClosedPatchUnivAlgebra

/-- Constant `ClosedPatchJets` on `univ : Set E`. -/
def closedPatchJetsConst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (k : ℕ) :
    ClosedPatchJets (univ : Set E) (fun _ : E => c) k where
  isOpen := isOpen_univ
  contDiffOn := contDiffOn_const
  jet j _ := match j with
    | 0 => (continuousMultilinearCurryFin0 ℝ E F).symm c
    | _ + 1 => 0
  agree j _ x _ := by
    rw [iteratedFDerivWithin_univ]
    cases j with
    | zero => ext m; simp [iteratedFDeriv_zero_apply]
    | succ j =>
      rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero j) c]
      ext m; simp
  continuous j _ := by
    cases j <;> exact continuousOn_const

theorem holderBudget_closedPatchJetsConst {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {ν : ℝ} (_hν₀ : 0 ≤ ν) (c : F) (k : ℕ) :
    HolderBudget (closedPatchJetsConst (E := E) c k) ν ‖c‖ := by
  refine ⟨fun j => match j with | 0 => ‖c‖ | _ + 1 => 0, 0, ⟨?_, le_rfl, ?_, ?_⟩, ?_⟩
  · intro j _
    cases j <;> simp
  · intro j _ x _
    cases j with
    | zero =>
      change ‖(continuousMultilinearCurryFin0 ℝ E F).symm c‖ ≤ ‖c‖
      rw [LinearIsometryEquiv.norm_map]
    | succ j =>
      change ‖(0 : SpatialJet E F (j + 1))‖ ≤ 0
      rw [norm_zero]
  · intro x _ y _ _
    cases k with
    | zero =>
      change ‖(continuousMultilinearCurryFin0 ℝ E F).symm c -
          (continuousMultilinearCurryFin0 ℝ E F).symm c‖ ≤ 0 * dist x y ^ ν
      simp
    | succ k =>
      change ‖(0 : SpatialJet E F (k + 1)) - 0‖ ≤ 0 * dist x y ^ ν
      simp
  · have hSum : (∑ j ∈ Finset.range (k + 1), match j with | 0 => ‖c‖ | _ + 1 => (0 : ℝ)) = ‖c‖ := by
      rw [Finset.sum_range_succ']
      simp
    rw [add_zero, hSum]

/-- Differentiate `ClosedPatchJets (univ : Set ℝ) g (k + 1)` to obtain `ClosedPatchJets`
for `deriv g` of order `k` with the same `HolderBudget`. -/
def derivClosedPatchJets {g : ℝ → ℝ} {k : ℕ}
    (J : ClosedPatchJets (univ : Set ℝ) g (k + 1)) :
    ClosedPatchJets (univ : Set ℝ) (deriv g) k :=
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  let Jf := compLeftClosedPatchJets eval1 (fun L => by
    change ‖L 1‖ ≤ ‖L‖
    simpa using L.le_opNorm (1 : ℝ)) J.derivative
  Jf.transfer (fun x _ => by
    change eval1 (fderivWithin ℝ g univ x) = deriv g x
    rw [fderivWithin_univ]
    rfl)

theorem holderBudget_derivClosedPatchJets {g : ℝ → ℝ} {k : ℕ} {ν B : ℝ}
    {J : ClosedPatchJets (univ : Set ℝ) g (k + 1)} (hJ : HolderBudget J ν B) :
    HolderBudget (derivClosedPatchJets J) ν B := by
  let eval1 : (ℝ →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)
  have hEval1 : ‖eval1‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun T => by
    simpa [eval1] using T.le_opNorm (1 : ℝ)
  have hJd : HolderBudget J.derivative ν B := by
    obtain ⟨M, H, hB, hSum⟩ := hJ
    refine ⟨fun j => M (j + 1), H, hB.derivative, ?_⟩
    rw [Finset.sum_range_succ'] at hSum
    linarith [hB.M_nonneg 0 (Nat.zero_le _)]
  have hJf : HolderBudget (compLeftClosedPatchJets eval1 (fun L => by
      change ‖L 1‖ ≤ ‖L‖
      simpa using L.le_opNorm (1 : ℝ)) J.derivative) ν B :=
    holderBudget_compLeftClosedPatchJets eval1 hEval1 hJd
  obtain ⟨M, H, hB, hSum⟩ := hJf
  exact ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩

theorem holderBudget_ofLe_univ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : E → F} {k m : ℕ} {ν B : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (J : ClosedPatchJets (univ : Set E) f k) (hJ : HolderBudget J ν B) (hmk : m ≤ k) :
    HolderBudget (closedPatchJetsOfLe J hmk) ν (4 * B) := by
  have hMVT : QuasiconvexMVT (univ : Set E) 1 := quasiconvexMVT_of_convex convex_univ
  have h := holderBudget_ofLe_mvt hMVT J hν₀ hν₁ hJ hmk
  exact holderBudget_mono h (by ring_nf; exact le_rfl)

/-- Extract order-`k` `ClosedPatchJets (univ : Set ℝ)` and `HolderBudget`s for
`liftCircle L h.val`, `deriv (liftCircle L h.val)`, and `deriv (deriv (liftCircle L h.val))`
when `h : HolderProfile L (k + 2) ν`. -/
theorem holderProfile_jets_012 {L ν : ℝ} [Fact (0 < L)] {k : ℕ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h : HolderProfile L (k + 2) ν) :
    ∃ (J₀ : ClosedPatchJets (univ : Set ℝ) (liftCircle L h.val) k)
      (J₁ : ClosedPatchJets (univ : Set ℝ) (deriv (liftCircle L h.val)) k)
      (J₂ : ClosedPatchJets (univ : Set ℝ) (deriv (deriv (liftCircle L h.val))) k)
      (B : ℝ), 0 ≤ B ∧
      HolderBudget J₀ ν B ∧ HolderBudget J₁ ν B ∧ HolderBudget J₂ ν B := by
  let J := closedPatchJets_of_holderProfile hν₀ h
  have hJ : HolderBudget J ν (((k + 2 : ℕ) + 2 : ℝ) * ‖h‖) :=
    holderBudget_closedPatchJets_of_holderProfile hν₀ h
  let Jd1 := derivClosedPatchJets J
  have hJd1 : HolderBudget Jd1 ν (((k + 2 : ℕ) + 2 : ℝ) * ‖h‖) :=
    holderBudget_derivClosedPatchJets hJ
  let Jd2 := derivClosedPatchJets Jd1
  have hJd2 : HolderBudget Jd2 ν (((k + 2 : ℕ) + 2 : ℝ) * ‖h‖) :=
    holderBudget_derivClosedPatchJets hJd1
  let J₀ := closedPatchJetsOfLe J (by omega : k ≤ k + 2)
  let J₁ := closedPatchJetsOfLe Jd1 (by omega : k ≤ k + 1)
  have hJ₀ := holderBudget_ofLe_univ hν₀ hν₁ J hJ (Nat.le_add_right k 2)
  have hJ₁ := holderBudget_ofLe_univ hν₀ hν₁ Jd1 hJd1 (Nat.le_add_right k 1)
  let B := 4 * (((k + 2 : ℕ) + 2 : ℝ) * ‖h‖)
  have hB_nn : 0 ≤ B := by positivity
  refine ⟨J₀, J₁, Jd2, B, hB_nn, hJ₀, hJ₁, holderBudget_mono hJd2 ?_⟩
  have hSum_nn : 0 ≤ ((k + 2 : ℕ) + 2 : ℝ) * ‖h‖ := by positivity
  linarith

end ClosedPatchUnivAlgebra

section WallHolderCapillary

theorem exists_pos_min_liftCircle {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    ∃ h_min : ℝ, 0 < h_min ∧ ∀ z : ℝ, h_min ≤ liftCircle L h z := by
  have hContL : Continuous (liftCircle L h) := hc.comp continuous_coinduced_rng
  obtain ⟨z₀, hz₀Mem, hz₀Min⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.mpr hL.le) hContL.continuousOn
  have hMinPos : 0 < liftCircle L h z₀ := hp (z₀ : AddCircle L)
  refine ⟨liftCircle L h z₀, hMinPos, fun z => ?_⟩
  let m : ℤ := ⌊z / L⌋
  let z' : ℝ := z - m • L
  have hz'_mem : z' ∈ Icc 0 L := by
    have hf1 : (m : ℝ) ≤ z / L := Int.floor_le (z / L)
    have hf2 : z / L < (m : ℝ) + 1 := Int.lt_floor_add_one (z / L)
    have h0 : 0 ≤ z' := by
      dsimp [z']
      rw [zsmul_eq_mul]
      have hMul : 0 ≤ (z / L - (m : ℝ)) * L := mul_nonneg (by linarith) hL.le
      calc 0 ≤ (z / L - (m : ℝ)) * L := hMul
        _ = z - (m : ℝ) * L := by field_simp [hL.ne']
    have hL' : z' ≤ L := by
      dsimp [z']
      rw [zsmul_eq_mul]
      have hMul : (z / L - (m : ℝ)) * L ≤ 1 * L :=
        mul_le_mul_of_nonneg_right (by linarith) hL.le
      calc z - (m : ℝ) * L = (z / L - (m : ℝ)) * L := by field_simp [hL.ne']
        _ ≤ 1 * L := hMul
        _ = L := one_mul L
    exact ⟨h0, hL'⟩
  have hzEq : liftCircle L h z = liftCircle L h z' := by
    have hzAdd : z = z' + m • L := by dsimp [z']; ring
    rw [hzAdd]
    exact periodic_add_zsmul (liftCircle L h) (liftCircle_periodic h) z' m
  rw [hzEq]
  exact hz₀Min hz'_mem

/-- On convex `univ : Set (ℝ × ℝ)`, construct `ClosedPatchJets` and `HolderBudget`
for `wallPullback L h.val (capillaryLoad γ h.val)` whenever `h : HolderProfile L (k + 2) ν`. -/
theorem closedPatchJets_capillaryLoad {L ν : ℝ} [Fact (0 < L)] (γ : ℝ) {k : ℕ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h : HolderProfile L (k + 2) ν) (hp : ∀ z, 0 < h z) :
    ∃ (J : ClosedPatchJets (univ : Set (ℝ × ℝ)) (wallPullback L h.val (capillaryLoad γ h.val)) k)
      (B : ℝ), 0 ≤ B ∧ HolderBudget J ν B := by
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  obtain ⟨h_min, hh_min_pos, hMin⟩ := exists_pos_min_liftCircle (Fact.out : 0 < L) hc hp
  obtain ⟨J₀, J₁, J₂, B, hB_nn, hJ₀, hJ₁, hJ₂⟩ := holderProfile_jets_012 hν₀ hν₁ h
  let fstCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let sndCLM : (ℝ × ℝ) →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hFst : ‖fstCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact le_max_left _ _
  have hSnd : ‖sndCLM‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun p => by
    rw [one_mul]; exact le_max_right _ _
  let Jh := closedPatchJetsCompLinear isOpen_univ sndCLM (mapsTo_univ _ _) J₀
  let Jh₁ := closedPatchJetsCompLinear isOpen_univ sndCLM (mapsTo_univ _ _) J₁
  let Jh₂ := closedPatchJetsCompLinear isOpen_univ sndCLM (mapsTo_univ _ _) J₂
  have hJh : HolderBudget Jh ν B := holderBudget_closedPatchJetsCompLinear isOpen_univ sndCLM hSnd _ hν₀ hJ₀
  have hJh₁ : HolderBudget Jh₁ ν B := holderBudget_closedPatchJetsCompLinear isOpen_univ sndCLM hSnd _ hν₀ hJ₁
  have hJh₂ : HolderBudget Jh₂ ν B := holderBudget_closedPatchJetsCompLinear isOpen_univ sndCLM hSnd _ hν₀ hJ₂
  obtain ⟨Jcos1, Bcos, hJcos1⟩ := exists_holderBudget_of_periodic_contDiffSucc (by positivity : 0 < 2 * Real.pi)
    hν₀ hν₁ k (Real.contDiff_cos.of_le le_top) Real.cos_periodic
  obtain ⟨Jsin1, Bsin, hJsin1⟩ := exists_holderBudget_of_periodic_contDiffSucc (by positivity : 0 < 2 * Real.pi)
    hν₀ hν₁ k (Real.contDiff_sin.of_le le_top) Real.sin_periodic
  let Jcos := closedPatchJetsCompLinear isOpen_univ fstCLM (mapsTo_univ _ _) Jcos1
  let Jsin := closedPatchJetsCompLinear isOpen_univ fstCLM (mapsTo_univ _ _) Jsin1
  have hJcos : HolderBudget Jcos ν Bcos :=
    holderBudget_closedPatchJetsCompLinear isOpen_univ fstCLM hFst _ hν₀ hJcos1
  have hJsin : HolderBudget Jsin ν Bsin :=
    holderBudget_closedPatchJetsCompLinear isOpen_univ fstCLM hFst _ hν₀ hJsin1
  let mulBilin : ℝ →L[ℝ] ℝ →L[ℝ] ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hMulNorm : ∀ a b : ℝ, ‖mulBilin a b‖ ≤ 1 * ‖a‖ * ‖b‖ := fun a b => by
    simp [mulBilin, Real.norm_eq_abs]
  obtain ⟨C_bil, hC_bil, hBil⟩ := exists_closedPatchJets_bilinear (E := ℝ × ℝ) k
  obtain ⟨Jh₁sq, hJh₁sq⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jh₁ Jh₁ hν₀ hν₁ hJh₁ hJh₁
  let J1 := closedPatchJetsConst (E := ℝ × ℝ) (1 : ℝ) k
  have hJ1 : HolderBudget J1 ν ‖(1 : ℝ)‖ := holderBudget_closedPatchJetsConst hν₀ (1 : ℝ) k
  let JnormSq := addClosedPatchJets J1 Jh₁sq
  have hJnormSq : HolderBudget JnormSq ν (‖(1 : ℝ)‖ + C_bil * 1 * B * B) :=
    holderBudget_addClosedPatchJets hJ1 hJh₁sq
  have hJnormSq_nn : 0 ≤ ‖(1 : ℝ)‖ + C_bil * 1 * B * B := holderBudget_nonneg hJnormSq
  obtain ⟨Bsq, hBsq, hSqrt⟩ := exists_closedPatchJets_sqrt (E := ℝ × ℝ) k ν 1
    (‖(1 : ℝ)‖ + C_bil * 1 * B * B) hν₀ hν₁ zero_lt_one hJnormSq_nn
  obtain ⟨Jw, hJw⟩ := hSqrt convex_univ JnormSq (fun p _ => by
    rw [JnormSq.value_eq (mem_univ p)]
    change 1 ≤ (1 : ℝ) + deriv (liftCircle L h.val) p.2 * deriv (liftCircle L h.val) p.2
    nlinarith [sq_nonneg (deriv (liftCircle L h.val) p.2)]) hJnormSq
  obtain ⟨Binvw, hBinvw, hInvW⟩ := exists_closedPatchJets_inv (E := ℝ × ℝ) k ν 1 Bsq hν₀ hν₁
    zero_lt_one hBsq
  obtain ⟨Jinvw, hJinvw⟩ := hInvW convex_univ Jw (fun p _ => by
    rw [Jw.value_eq (mem_univ p)]
    change 1 ≤ Real.sqrt ((1 : ℝ) + deriv (liftCircle L h.val) p.2 * deriv (liftCircle L h.val) p.2)
    rw [Real.one_le_sqrt]
    nlinarith [sq_nonneg (deriv (liftCircle L h.val) p.2)]) hJw
  obtain ⟨Jhw, hJhw⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jh Jw hν₀ hν₁ hJh hJw
  have hJhw_nn : 0 ≤ C_bil * 1 * B * Bsq := holderBudget_nonneg hJhw
  obtain ⟨Binvhw, hBinvhw, hInvHW⟩ := exists_closedPatchJets_inv (E := ℝ × ℝ) k ν h_min
    (C_bil * 1 * B * Bsq) hν₀ hν₁ hh_min_pos hJhw_nn
  obtain ⟨Jinvhw, hJinvhw⟩ := hInvHW convex_univ Jhw (fun p _ => by
    rw [Jhw.value_eq (mem_univ p)]
    change h_min ≤ liftCircle L h.val p.2 *
      Real.sqrt ((1 : ℝ) + deriv (liftCircle L h.val) p.2 * deriv (liftCircle L h.val) p.2)
    have hw1 : 1 ≤ Real.sqrt ((1 : ℝ) + deriv (liftCircle L h.val) p.2 * deriv (liftCircle L h.val) p.2) :=
      Real.one_le_sqrt.mpr (by nlinarith [sq_nonneg (deriv (liftCircle L h.val) p.2)])
    calc h_min = h_min * 1 := (mul_one _).symm
      _ ≤ liftCircle L h.val p.2 * _ := mul_le_mul (hMin p.2) hw1 zero_le_one (hh_min_pos.trans_le (hMin p.2)).le)
    hJhw
  obtain ⟨Jinvw2, hJinvw2⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jinvw Jinvw hν₀ hν₁ hJinvw hJinvw
  obtain ⟨Jinvw3, hJinvw3⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jinvw Jinvw2 hν₀ hν₁ hJinvw hJinvw2
  obtain ⟨Jk2, hJk2⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jh₂ Jinvw3 hν₀ hν₁ hJh₂ hJinvw3
  let Jk2neg := smulClosedPatchJets (-1 : ℝ) Jk2
  have hJk2neg := holderBudget_smulClosedPatchJets (-1 : ℝ) hJk2
  let Jkappa := addClosedPatchJets Jinvhw Jk2neg
  have hJkappa := holderBudget_addClosedPatchJets hJinvhw hJk2neg
  let Jgκ := smulClosedPatchJets (-γ) Jkappa
  have hJgκ := holderBudget_smulClosedPatchJets (-γ) hJkappa
  obtain ⟨Jn0, hJn0⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jcos Jinvw hν₀ hν₁ hJcos hJinvw
  obtain ⟨Jn1, hJn1⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jsin Jinvw hν₀ hν₁ hJsin hJinvw
  obtain ⟨Jh1w, hJh1w⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jh₁ Jinvw hν₀ hν₁ hJh₁ hJinvw
  let Jn2 := smulClosedPatchJets (-1 : ℝ) Jh1w
  have hJn2 := holderBudget_smulClosedPatchJets (-1 : ℝ) hJh1w
  obtain ⟨Jc0, hJc0⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jgκ Jn0 hν₀ hν₁ hJgκ hJn0
  obtain ⟨Jc1, hJc1⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jgκ Jn1 hν₀ hν₁ hJgκ hJn1
  obtain ⟨Jc2, hJc2⟩ := hBil mulBilin 1 zero_le_one hMulNorm convex_univ Jgκ Jn2 hν₀ hν₁ hJgκ hJn2
  let emb (i : Fin 3) : ℝ →L[ℝ] Cartesian :=
    (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i 1)
  have hEmb (i : Fin 3) : ‖emb i‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun r => by
    change ‖r • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 * ‖r‖
    rw [one_mul, norm_smul, show ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ = 1 by simp,
      mul_one]
  let Jv0 := compLeftClosedPatchJets (emb 0) (fun r => ((emb 0).le_opNorm r).trans
    (mul_le_of_le_one_left (norm_nonneg r) (hEmb 0))) Jc0
  let Jv1 := compLeftClosedPatchJets (emb 1) (fun r => ((emb 1).le_opNorm r).trans
    (mul_le_of_le_one_left (norm_nonneg r) (hEmb 1))) Jc1
  let Jv2 := compLeftClosedPatchJets (emb 2) (fun r => ((emb 2).le_opNorm r).trans
    (mul_le_of_le_one_left (norm_nonneg r) (hEmb 2))) Jc2
  have hJv0 := holderBudget_compLeftClosedPatchJets (emb 0) (hEmb 0) hJc0
  have hJv1 := holderBudget_compLeftClosedPatchJets (emb 1) (hEmb 1) hJc1
  have hJv2 := holderBudget_compLeftClosedPatchJets (emb 2) (hEmb 2) hJc2
  let Jtot := addClosedPatchJets (addClosedPatchJets Jv0 Jv1) Jv2
  have hJtot := holderBudget_addClosedPatchJets (holderBudget_addClosedPatchJets hJv0 hJv1) hJv2
  refine ⟨Jtot.transfer (fun p _ => ?_), _, holderBudget_nonneg hJtot, ?_⟩
  · rw [wallPullback_capillaryLoad γ h.val hp p]
    have hw_pos : 0 < Real.sqrt (1 + deriv (liftCircle L h.val) p.2 ^ 2) :=
      Real.sqrt_pos.mpr (by positivity)
    ext i
    simp only [emb, mulBilin, fstCLM, sndCLM, Function.comp_apply, Pi.add_apply, Pi.smul_apply,
      PiLp.add_apply, PiLp.smul_apply, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.coe_id', id_eq, ContinuousLinearMap.mul_apply',
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul,
      curvature, wallNormal, normalFactor, PiLp.single_apply, Fin.isValue]
    simp_rw [← sq]
    fin_cases i <;>
      · simp
        field_simp [(hp (p.2 : AddCircle L)).ne', hw_pos.ne']
        ring
  · obtain ⟨M, H, hB, hSum⟩ := hJtot
    exact ⟨M, H, ⟨hB.M_nonneg, hB.H_nonneg, hB.jet_le, hB.increment_le⟩, hSum⟩

theorem hasWallHolder_capillaryLoad {L ν : ℝ} [Fact (0 < L)] (γ : ℝ) {k : ℕ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (h : HolderProfile L (k + 2) ν) (hp : ∀ z, 0 < h z) :
    HasWallHolder L h.val k ν (capillaryLoad γ h.val) := by
  obtain ⟨J, _, _, M, H, hB, _⟩ := closedPatchJets_capillaryLoad γ hν₀ hν₁ h hp
  exact ⟨J, M, H, hB⟩

end WallHolderCapillary

section VolumeAndAgreement

theorem zero_lt_volume_real_fundamentalTube {L : ℝ} (hL : 0 < L) {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    0 < volume.real (fundamentalTube h) := by
  have hContL : Continuous (liftCircle L h) := hc.comp continuous_coinduced_rng
  obtain ⟨h_min, hh_min_pos, hMin⟩ := exists_pos_min_liftCircle hL hc hp
  obtain ⟨z₁, _, hz₁Max⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hL.le) hContL.continuousOn
  have hMax : ∀ z : ℝ, liftCircle L h z ≤ liftCircle L h z₁ := fun z => by
    let m : ℤ := ⌊z / L⌋
    let z' : ℝ := z - m • L
    have hz'_mem : z' ∈ Icc 0 L := by
      have h0 : 0 ≤ z' := by
        dsimp [z']; rw [zsmul_eq_mul]
        have hMul : 0 ≤ (z / L - (m : ℝ)) * L := mul_nonneg (Int.fract_nonneg (z / L)) hL.le
        calc 0 ≤ (z / L - (m : ℝ)) * L := hMul
          _ = z - (m : ℝ) * L := by field_simp [hL.ne']
      have hL' : z' ≤ L := by
        dsimp [z']; rw [zsmul_eq_mul]
        have hMul : (z / L - (m : ℝ)) * L ≤ 1 * L :=
          mul_le_mul_of_nonneg_right (Int.fract_lt_one (z / L)).le hL.le
        calc z - (m : ℝ) * L = (z / L - (m : ℝ)) * L := by field_simp [hL.ne']
          _ ≤ 1 * L := hMul
          _ = L := one_mul L
      exact ⟨h0, hL'⟩
    have hzEq : liftCircle L h z = liftCircle L h z' := by
      have hzAdd : z = z' + m • L := by dsimp [z']; ring
      rw [hzAdd]
      exact periodic_add_zsmul (liftCircle L h) (liftCircle_periodic h) z' m
    rw [hzEq]
    exact hz₁Max hz'_mem
  let R : ℝ := liftCircle L h z₁
  have hR_nn : 0 ≤ R := (hp (z₁ : AddCircle L)).le
  let ε : ℝ := min (h_min / 4) (L / 4)
  have hε_pos : 0 < ε := lt_min (by positivity) (by positivity)
  let equiv := (WithLp.equiv 2 (Fin 3 → ℝ))
  have hPres : MeasurePreserving equiv (volume : Measure Cartesian) (volume : Measure (Fin 3 → ℝ)) :=
    PiLp.volume_preserving_ofLp (Fin 3)
  let smallBox : Set (Fin 3 → ℝ) :=
    Set.pi univ fun i => match i with
      | 0 => Ioo (-ε) ε
      | 1 => Ioo (-ε) ε
      | 2 => Ioo (L / 4) (3 * L / 4)
  let bigBox : Set (Fin 3 → ℝ) :=
    Set.pi univ fun i => match i with
      | 0 => Icc (-R) R
      | 1 => Icc (-R) R
      | 2 => Icc 0 L
  have hSubSmall : equiv ⁻¹' smallBox ⊆ fundamentalTube h := by
    intro x hx
    simp only [mem_preimage, smallBox, Set.mem_pi] at hx
    have hx0 : x 0 ∈ Ioo (-ε) ε := hx 0 (mem_univ 0)
    have hx1 : x 1 ∈ Ioo (-ε) ε := hx 1 (mem_univ 1)
    have hx2 : x 2 ∈ Ioo (L / 4) (3 * L / 4) := hx 2 (mem_univ 2)
    refine ⟨?_, ?_⟩
    · change ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < liftCircle L h (x 2)
      have hSq : (x 0) ^ 2 + (x 1) ^ 2 < h_min ^ 2 := by
        have h0a : |x 0| < h_min / 4 := abs_lt.mpr
          ⟨by linarith [hx0.1, min_le_left (h_min / 4) (L / 4)],
           by linarith [hx0.2, min_le_left (h_min / 4) (L / 4)]⟩
        have h1a : |x 1| < h_min / 4 := abs_lt.mpr
          ⟨by linarith [hx1.1, min_le_left (h_min / 4) (L / 4)],
           by linarith [hx1.2, min_le_left (h_min / 4) (L / 4)]⟩
        have h0sq : (x 0) ^ 2 ≤ (h_min / 4) ^ 2 := by
          nlinarith [sq_abs (x 0), h0a.le, abs_nonneg (x 0)]
        have h1sq : (x 1) ^ 2 ≤ (h_min / 4) ^ 2 := by
          nlinarith [sq_abs (x 1), h1a.le, abs_nonneg (x 1)]
        nlinarith [sq_nonneg h_min]
      have hNorm : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ < h_min := by
        rw [EuclideanSpace.norm_eq]
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          Real.norm_eq_abs, sq_abs]
        exact (Real.sqrt_lt' hh_min_pos).mpr hSq
      exact hNorm.trans_le (hMin (x 2))
    · change x 2 ∈ Ico 0 L
      exact ⟨by linarith [hx2.1, hL], by linarith [hx2.2, hL]⟩
  have hSubBig : fundamentalTube h ⊆ equiv ⁻¹' bigBox := by
    intro x hx
    simp only [mem_preimage, bigBox, Set.mem_pi]
    have hNorm : ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ ≤ R :=
      (hx.1 : ‖(periodicProjection L x).1‖ < h (x 2 : AddCircle L)).le.trans (hMax (x 2))
    intro i _
    fin_cases i
    · change x 0 ∈ Icc (-R) R
      have h0 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) 0).trans hNorm
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using h0)
    · change x 1 ∈ Icc (-R) R
      have h1 := (PiLp.norm_apply_le (WithLp.toLp 2 ![x 0, x 1] : Transverse) 1).trans hNorm
      exact abs_le.mp (by simpa [Real.norm_eq_abs] using h1)
    · change x 2 ∈ Icc 0 L
      exact Ico_subset_Icc_self hx.2
  have hVolPos : 0 < volume (fundamentalTube h) := by
    have hMeasSmall : MeasurableSet smallBox :=
      MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Ioo
    have hSmallPos : 0 < volume smallBox := by
      rw [volume_pi, Measure.pi_pi, Fin.prod_univ_three]
      dsimp only
      simp only [Real.volume_Ioo]
      exact ENNReal.mul_pos
        (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by linarith)).ne'
          (ENNReal.ofReal_pos.mpr (by linarith)).ne').ne'
        (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hPrePos : 0 < volume (equiv ⁻¹' smallBox) := by
      rw [hPres.measure_preimage hMeasSmall.nullMeasurableSet]
      exact hSmallPos
    exact lt_of_lt_of_le hPrePos (measure_mono hSubSmall)
  have hVolFin : volume (fundamentalTube h) < ⊤ := by
    have hMeasBig : MeasurableSet bigBox :=
      MeasurableSet.univ_pi fun i => by fin_cases i <;> exact measurableSet_Icc
    have hBigFin : volume bigBox < ⊤ := by
      rw [volume_pi, Measure.pi_pi, lt_top_iff_ne_top]
      exact ENNReal.prod_ne_top fun i _ => by fin_cases i <;> simp [Real.volume_Icc]
    have hPreFin : volume (equiv ⁻¹' bigBox) < ⊤ := by
      rw [hPres.measure_preimage hMeasBig.nullMeasurableSet]
      exact hBigFin
    exact lt_of_le_of_lt (measure_mono hSubBig) hPreFin
  exact ENNReal.toReal_pos hVolPos.ne' hVolFin.ne

/-- Any solution of the augmented Stokes traction problem with `(f, d, b, c) = (0, 0, capillaryLoad γ h, 0)`
must have zero Lagrange multiplier `ℓ = 0`. -/
theorem augmentedStokes_capillary_ell_zero {L : ℝ} [Fact (0 < L)] {η γ : ℝ}
    {h : AddCircle L → ℝ} (hh : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} {ℓ : ℝ}
    (hSol : IsAugmentedStokesSolution η h 0 0 (capillaryLoad γ h) 0 u p ℓ) :
    ℓ = 0 := by
  have hL : 0 < L := Fact.out
  have hc : Continuous h := continuous_coinduced_dom.mpr hh.continuous
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hDeriv1 : ContDiff ℝ 1 (deriv (liftCircle L h)) :=
    (contDiff_succ_iff_deriv (n := 1)).mp hh |>.2.2
  have hDeriv2 : Continuous (deriv (deriv (liftCircle L h))) := hDeriv1.continuous_deriv_one
  let w : ℝ → ℝ := fun z => Real.sqrt (1 + deriv (liftCircle L h) z ^ 2)
  have hw_cont : Continuous w := (continuous_const.add (hDeriv1.continuous.pow 2)).sqrt
  have hw_pos : ∀ z, 0 < w z := fun z => Real.sqrt_pos.mpr (by positivity)
  have hκ_cont : Continuous (curvature h) := by
    unfold curvature
    exact (continuous_const.div (hh.continuous.mul hw_cont) fun z =>
      (mul_pos (hp (z : AddCircle L)) (hw_pos z)).ne').sub
      (hDeriv2.div (hw_cont.pow 3) fun z => pow_ne_zero 3 (hw_pos z).ne')
  have hn_cont : Continuous (fun q : ℝ × ℝ => wallNormal (liftCircle L h) q.1 q.2) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact (Real.continuous_cos.comp continuous_fst).div
        (hw_cont.comp continuous_snd) (fun q => (hw_pos q.2).ne')
    · exact (Real.continuous_sin.comp continuous_fst).div
        (hw_cont.comp continuous_snd) (fun q => (hw_pos q.2).ne')
    · exact (hDeriv1.continuous.comp continuous_snd).neg.div
        (hw_cont.comp continuous_snd) (fun q => (hw_pos q.2).ne')
  have hbCont : ContinuousOn (wallPullback L h (capillaryLoad γ h)) univ := by
    have hEq : wallPullback L h (capillaryLoad γ h) = fun q : ℝ × ℝ =>
        (-γ * curvature h q.2) • wallNormal (liftCircle L h) q.1 q.2 :=
      funext (wallPullback_capillaryLoad γ h hp)
    rw [hEq]
    exact (((continuous_const.mul (hκ_cont.comp continuous_snd)).smul hn_cont)).continuousOn
  let e2 : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let ψ : PeriodicSpace L → Cartesian := fun _ => e2
  let f_tot : Velocity L := fun _ => ℓ • e2
  have hMom : ∀ x ∈ liftedTube h,
      (-η) • InnerProductSpace.laplacianWithin (liftField L u) (liftedTube h) x +
        gradientWithin (liftField L p) (liftedTube h) x = liftField L f_tot x := by
    intro x hx
    simpa [f_tot, liftField] using hSol.momentum x hx
  have hIBP := stress_ibp_on_fundamentalTube hh hp η hSol.velocityInterior hSol.velocityClosure
    hSol.pressureInterior hSol.pressureClosure (d := (0 : Pressure L)) contDiffOn_const
    (dGrad := fun _ => (0 : Cartesian)) continuousOn_const
    (fun x hx => by
      have hd : HasFDerivWithinAt (fun _ : Cartesian => (0 : ℝ)) 0 (liftedTube h) x :=
        hasFDerivWithinAt_const (𝕜 := ℝ) (0 : ℝ) x (liftedTube h)
      change (InnerProductSpace.toDual ℝ Cartesian).symm
        (fderivWithin ℝ (fun _ : Cartesian => (0 : ℝ)) (liftedTube h) x) = 0
      rw [hd.fderivWithin (hOpenU.uniqueDiffWithinAt hx), map_zero])
    (f_tot := f_tot) continuousOn_const hMom hSol.incompressible
    (b := capillaryLoad γ h) hbCont (fun x hx => hSol.traction x hx)
    (ψ := ψ) (contDiffOn_const (c := e2))
  have hLHS :
      (∫ x in fundamentalTube h,
        frobeniusPairing (stress η (liftField L p x)
            (fderivWithin ℝ (liftField L u) (liftedTube h) x))
          (fderivWithin ℝ (liftField L ψ) (liftedTube h) x)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => ?_
    have hD : fderivWithin ℝ (liftField L ψ) (liftedTube h) x = 0 := by
      rw [fderivWithin_of_isOpen hOpenU hx.1]
      exact (hasFDerivAt_const e2 x).fderiv
    rw [hD]
    simp [frobeniusPairing]
  have hVol :
      (∫ x in fundamentalTube h, ⟪liftField L f_tot x - η • (0 : Cartesian), liftField L ψ x⟫_ℝ) =
        volume.real (fundamentalTube h) * ℓ := by
    have hFun : (fun x : Cartesian =>
        ⟪liftField L f_tot x - η • (0 : Cartesian), liftField L ψ x⟫_ℝ) = fun _ => ℓ := by
      funext x
      change ⟪ℓ • e2 - η • (0 : Cartesian), e2⟫_ℝ = ℓ
      simp only [e2, smul_zero, sub_zero, real_inner_smul_left,
        EuclideanSpace.inner_single_left, map_one, PiLp.single_apply, Fin.isValue,
        ↓reduceIte, mul_one]
    rw [hFun, setIntegral_const, smul_eq_mul]
  let capDeriv : ℝ → ℝ := fun z =>
    -(liftCircle L h z * w z * curvature h z * (-(deriv (liftCircle L h) z) / w z))
  have hCapHasDeriv : ∀ z : ℝ, HasDerivAt (fun x => liftCircle L h x / w x) (capDeriv z) z := by
    intro z
    have hd1 : HasDerivAt (liftCircle L h) (deriv (liftCircle L h) z) z :=
      (hh.of_le one_le_two).differentiable one_ne_zero z |>.hasDerivAt
    have hd2 : HasDerivAt (deriv (liftCircle L h)) (deriv (deriv (liftCircle L h)) z) z :=
      hDeriv1.differentiable one_ne_zero z |>.hasDerivAt
    simpa [capDeriv, curvature, w] using
      hasDerivAt_capillaryRadius (hp (z : AddCircle L)) hd1 hd2
  have hCapDerivCont : Continuous capDeriv := by
    unfold capDeriv
    exact ((hh.continuous.mul hw_cont).mul hκ_cont |>.mul
      (hDeriv1.continuous.neg.div hw_cont fun z => (hw_pos z).ne')).neg
  have hWall : tubeWallPairing L h (liftField L (capillaryLoad γ h)) (liftField L ψ) = 0 := by
    unfold tubeWallPairing
    have hInner (z : ℝ) :
        (∫ θ in Ico 0 (2 * Real.pi),
          ⟪liftField L (capillaryLoad γ h) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
            liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
            (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))) =
          (2 * Real.pi * γ) * capDeriv z := by
      have hFun : (fun θ : ℝ =>
          ⟪liftField L (capillaryLoad γ h) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
            liftField L ψ (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
            (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))) =
          fun _ => γ * capDeriv z := by
        funext θ
        have hPt : tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) = wallParam (liftCircle L h) θ z := by
          ext i; fin_cases i <;> simp [tubeWallPoint, wallParam]
        rw [hPt]
        change ⟪wallPullback L h (capillaryLoad γ h) (θ, z), e2⟫_ℝ * (liftCircle L h z * w z) =
          γ * capDeriv z
        rw [wallPullback_capillaryLoad γ h hp (θ, z)]
        have hInnerE2 : ⟪(-γ * curvature h z) • wallNormal (liftCircle L h) θ z, e2⟫_ℝ =
            (-γ * curvature h z) * (-(deriv (liftCircle L h) z) / w z) := by
          rw [real_inner_smul_left]
          have he2_inner : ⟪wallNormal (liftCircle L h) θ z, e2⟫_ℝ =
              wallNormal (liftCircle L h) θ z 2 := by
            simp [e2, EuclideanSpace.inner_single_right]
          rw [he2_inner, wallNormal_axial]
          rfl
        rw [hInnerE2]
        dsimp [capDeriv]
        ring
      rw [hFun, setIntegral_const, smul_eq_mul]
      have hVol2pi : volume.real (Ico (0 : ℝ) (2 * Real.pi)) = 2 * Real.pi := by
        rw [Measure.real_def, Real.volume_Ico, sub_zero, ENNReal.toReal_ofReal (by positivity)]
      rw [hVol2pi]
      ring
    simp_rw [hInner]
    rw [restrict_Ico_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hL.le,
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hCapHasDeriv z)
        (hCapDerivCont.intervalIntegrable 0 L)]
    have hPerH : liftCircle L h L = liftCircle L h 0 := by
      simpa using liftCircle_periodic h 0
    have hPerD : deriv (liftCircle L h) L = deriv (liftCircle L h) 0 := by
      have hFunPer : (fun x => liftCircle L h (x + L)) = liftCircle L h :=
        funext (liftCircle_periodic h)
      have hD : deriv (fun x => liftCircle L h (x + L)) 0 = deriv (liftCircle L h) (0 + L) :=
        deriv_comp_add_const _ L 0
      simpa [hFunPer, zero_add] using hD.symm
    simp [w, hPerH, hPerD]
  rw [hLHS, hVol, hWall, add_zero] at hIBP
  have hVtPos := zero_lt_volume_real_fundamentalTube hL hc hp
  rcases mul_eq_zero.mp hIBP.symm with h0 | h0
  · exact absurd h0 hVtPos.ne'
  · exact h0

private theorem hasClosedTubeHolder_zero {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (k : ℕ) (ν : ℝ)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    HasClosedTubeHolder L h k ν (0 : PeriodicSpace L → F) := by
  have hLift : liftField L (0 : PeriodicSpace L → F) = fun _ => (0 : F) := rfl
  refine ⟨{
    isOpen := isOpen_liftedTube hc
    contDiffOn := contDiffOn_const
    jet := fun _ _ => 0
    agree := fun j _ x hx => by
      rw [hLift, iteratedFDerivWithin_of_isOpen j (isOpen_liftedTube hc) hx]
      cases j with
      | zero => ext v; simp
      | succ j =>
        rw [iteratedFDeriv_const_of_ne (𝕜 := ℝ) (Nat.succ_ne_zero j) (0 : F)]
        ext v; simp
    continuous := fun _ _ => continuousOn_const }, fun _ _ => rfl, fun _ => 0, 0,
    ⟨fun _ _ => le_rfl, le_rfl, fun _ _ _ _ => by simp, fun _ _ _ _ _ => by simp⟩⟩

/-- Every classical Stokes solution `(u, p)` on a `HolderProfile L (m + 3) ν` tube has
closed-tube Hölder regularity `HasClosedTubeHolder L h (m + 2) ν u` and
`HasClosedTubeHolder L h (m + 1) ν p`. -/
theorem classicalStokes_hasClosedTubeHolder (hS07 : S07.Lemma02Statement.statement)
    (L : ℝ) [Fact (0 < L)] (η γ : ℝ) (hη : 0 < η) (hγ : 0 < γ)
    (m : ℕ) (ν : ℝ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h : HolderProfile L (m + 3) ν) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} (hSt : ClassicalStokes η γ h.val u p) :
    HasClosedTubeHolder L h.val (m + 2) ν u ∧ HasClosedTubeHolder L h.val (m + 1) ν p := by
  have hc : Continuous h.val := continuous_coinduced_dom.mpr h.property.1.continuous
  have hh2 : ContDiff ℝ 2 (liftCircle L h.val) :=
    h.property.1.of_le (by exact_mod_cast (show 2 ≤ m + 3 by omega))
  obtain ⟨C, U, P, Λ, _hC, hSol, _, _⟩ := hS07 L η hη m ν hν₀ hν₁ h hp
  have hf0 : HasClosedTubeHolder L h.val m ν (0 : Velocity L) :=
    hasClosedTubeHolder_zero hc m ν
  have hf0Eq : VelocityO2EquivariantOn (closure (tube h.val)) (0 : Velocity L) := by
    intro q _
    refine ⟨fun θ => ?_, ?_⟩ <;> ext i <;> fin_cases i <;> simp [rotateCartesian]
  have hd0 : HasClosedTubeHolder L h.val (m + 1) ν (0 : Pressure L) :=
    hasClosedTubeHolder_zero hc (m + 1) ν
  have hd0Inv : ScalarO2InvariantOn (closure (tube h.val)) (0 : Pressure L) := fun _ _ =>
    ⟨fun _ => rfl, rfl⟩
  have hbCap : HasWallHolder L h.val (m + 1) ν (capillaryLoad γ h.val) :=
    hasWallHolder_capillaryLoad γ hν₀.le hν₁.le h hp
  have hbEquiv : VelocityO2EquivariantOn (surface h.val) (capillaryLoad γ h.val) :=
    velocityO2EquivariantOn_capillaryLoad γ h.val
  let uTilde := U 0 0 (capillaryLoad γ h.val) 0
  let pTilde := P 0 0 (capillaryLoad γ h.val) 0
  let ℓ := Λ 0 0 (capillaryLoad γ h.val) 0
  obtain ⟨huTilde, hpTilde, hAug, _, _⟩ :=
    hSol 0 0 (capillaryLoad γ h.val) 0 hf0 hf0Eq hd0 hd0Inv hbCap hbEquiv
  have hEll : ℓ = 0 := augmentedStokes_capillary_ell_zero hh2 hp hAug
  have hStTilde : ClassicalStokes η γ h.val uTilde pTilde :=
    { velocityInterior := hAug.velocityInterior
      velocityClosure := hAug.velocityClosure
      pressureInterior := hAug.pressureInterior
      pressureClosure := hAug.pressureClosure
      axisymmetric := axisymmetricOn_of_velocityO2EquivariantOn hAug.velocityEquivariant
      swirlFree := swirlFreeOn_of_velocityO2EquivariantOn hAug.velocityEquivariant
      momentum := fun x hx => by
        have hM := hAug.momentum x hx
        rw [show Λ 0 0 (capillaryLoad γ h.val) 0 = 0 from hEll, zero_smul, add_zero] at hM
        simpa [liftField] using hM
      incompressible := fun x hx => by
        simpa [liftField] using hAug.incompressible x hx
      traction := fun x hx => by
        have hT := hAug.traction x hx
        rw [liftField_capillaryLoad] at hT
        exact hT
      axialNormalization := hAug.axialIntegral }
  have hSame : SameStokesFields h.val u uTilde p pTilde :=
    S07.Lemma02.classicalAgreement_of_inputs L η γ hη hγ m ν hν₀ hν₁ h hp uTilde u pTilde p
      huTilde hpTilde hStTilde hSt
  refine ⟨?_, ?_⟩
  · exact ((hasClosedTubeHolder_of_eqOn hc hp hSame.1).1).mpr huTilde
  · exact ((hasClosedTubeHolder_of_eqOn hc hp hSame.2).1).mpr hpTilde

end VolumeAndAgreement

end

end DropFormation.Manuscript.AppF.Lemma05StokesAgreement


