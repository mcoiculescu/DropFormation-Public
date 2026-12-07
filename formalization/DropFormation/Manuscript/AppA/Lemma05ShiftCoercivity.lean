import DropFormation.Manuscript.AppA.Lemma02Orthogonal
import DropFormation.Manuscript.AppA.Lemma02WeakH1Closed
import DropFormation.Manuscript.AppA.Lemma02WeakRigid
import DropFormation.Manuscript.AppA.Lemma02ZeroTrace
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
import DropFormation.Manuscript.AppA.Lemma03WeakUniqueness
import DropFormation.Manuscript.AppC.Lemma02Stress
import Mathlib.MeasureTheory.Function.Holder

/-!
# Shifted Korn coercivity on the cap

The shift controls the kernel of the strain. The first Korn inequality and
compactness of the velocity projection then control the full weak H¹ norm.
The shift in the estimate is multiplication by the square root of the
nonnegative coefficient in the momentum equation.
-/

namespace DropFormation.Manuscript.AppA.Lemma05ShiftCoercivity

open Filter MeasureTheory Set
open Lemma01ZeroTraceGraph (FrobeniusGradient)
open Lemma02Orthogonal Lemma02WeakH1Closed Lemma02WeakRigid
open Lemma02ZeroTrace (GradientLp strainLp strainLp_ae)
open Lemma03PhysicalGradient Lemma03PhysicalH1 Lemma03WeakUniqueness
open AppC.Lemma02Stress (gradientDensity strainDensity)
open scoped ENNReal InnerProductSpace Topology

noncomputable section

section Compactness

variable {V E S W : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup S] [NormedSpace ℝ S]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A bounded shift that removes the strain kernel gives quadratic coercivity. -/
theorem exists_shifted_quadratic_coercivity (D : V →L[ℝ] E) (R : V →L[ℝ] S)
    (J : V →L[ℝ] W) (hCompact : IsCompactOperator J) {C γ : ℝ}
    (hC : 0 < C) (hγ : 0 < γ) (hKorn : ∀ v, ‖v‖ ≤ C * (‖D v‖ + ‖J v‖))
    (hKernel : ∀ v, D v = 0 → R v = 0 → v = 0) :
    ∃ c > 0, ∀ v : V, c * ‖v‖ ^ 2 ≤ γ * ‖D v‖ ^ 2 + ‖R v‖ ^ 2 := by
  let L := D.prod R
  have hL (v : V) : ‖L v‖ = max ‖D v‖ ‖R v‖ := rfl
  obtain ⟨B, hB, hBound⟩ := exists_norm_le_strain L J hCompact hC
    (fun v => (hKorn v).trans (mul_le_mul_of_nonneg_left
      (add_le_add ((le_max_left ‖D v‖ ‖R v‖).trans_eq (hL v).symm) le_rfl) hC.le))
    (fun v hv => hKernel v (congrArg Prod.fst hv) (congrArg Prod.snd hv))
  let θ := min γ 1
  have hθ : 0 < θ := lt_min hγ zero_lt_one
  have hc : 0 < θ / B ^ 2 := div_pos hθ (pow_pos hB 2)
  refine ⟨θ / B ^ 2, hc, fun v => ?_⟩
  have hSq : ‖v‖ ^ 2 ≤ B ^ 2 * ‖L v‖ ^ 2 := by
    simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg v) (hBound v) 2
  have hD : θ * ‖D v‖ ^ 2 ≤ γ * ‖D v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left γ 1) (sq_nonneg _)
  have hR : θ * ‖R v‖ ^ 2 ≤ ‖R v‖ ^ 2 := by
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (min_le_right γ 1) (sq_nonneg ‖R v‖)
  calc
    _ ≤ (θ / B ^ 2) * (B ^ 2 * ‖L v‖ ^ 2) := mul_le_mul_of_nonneg_left hSq hc.le
    _ = θ * ‖L v‖ ^ 2 := by rw [← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ hB.ne')]
    _ ≤ _ := by
      rw [hL]
      rcases le_total ‖D v‖ ‖R v‖ with h | h
      · rw [max_eq_right h]
        exact hR.trans (le_add_of_nonneg_left (mul_nonneg hγ.le (sq_nonneg _)))
      · rw [max_eq_left h]
        exact hD.trans (le_add_of_nonneg_right (sq_nonneg _))

end Compactness

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ ⊤) := ⟨le_top⟩

/-- A smooth compactly supported shift has a bounded square root. -/
theorem memLp_sqrt_shift {Ω : Set Cartesian} {ρ : Cartesian → ℝ}
    (hρ : Continuous ρ) (hρc : HasCompactSupport ρ) :
    MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω) :=
  hρ.sqrt.memLp_of_hasCompactSupport (hρc.comp_left Real.sqrt_zero)

/-- Multiplication of the velocity by the square root of the shift. -/
def shiftProjection {Ω : Set Cartesian} {ρ : Cartesian → ℝ}
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω)) :
    VelocityJets Ω →L[ℝ] VelocityLp Ω :=
  (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian).holderL
    (volume.restrict Ω) ⊤ 2 2) (hρ.toLp _)).comp (velocityProjection Ω)

theorem shiftProjection_ae {Ω : Set Cartesian} {ρ : Cartesian → ℝ}
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω)) (v : VelocityJets Ω) :
    shiftProjection hρ v =ᵐ[volume.restrict Ω] fun x => Real.sqrt (ρ x) • v.val.1 x := by
  let M : ℝ →L[ℝ] Cartesian →L[ℝ] Cartesian := ContinuousLinearMap.lsmul ℝ ℝ
  change M.holder 2 (hρ.toLp _) v.val.1 =ᵐ[volume.restrict Ω] _
  refine (M.coeFn_holder (r := 2) (hρ.toLp _) v.val.1).trans ?_
  filter_upwards [hρ.coeFn_toLp] with x hx
  exact congrArg (fun t : ℝ => t • v.val.1 x) hx

/-- The symmetric weak gradient as a Frobenius-valued L² field. -/
def frobeniusStrainProjection (Ω : Set Cartesian) :
    VelocityJets Ω →L[ℝ] Lp FrobeniusGradient 2 (volume.restrict Ω) :=
  let G := (ContinuousLinearMap.snd ℝ (VelocityLp Ω) (GradientLp Ω)).domRestrict (weakH1Jets volume Ω)
  (cartesianFrobenius.toContinuousLinearMap.compLpL 2 (volume.restrict Ω)).comp
    ((strainLp Ω).comp G)

theorem frobeniusStrainProjection_ae {Ω : Set Cartesian} (v : VelocityJets Ω) :
    frobeniusStrainProjection Ω v =ᵐ[volume.restrict Ω]
      fun x => cartesianFrobenius (strain (v.val.2 x)) := by
  refine (cartesianFrobenius.toContinuousLinearMap.coeFn_compLpL (p := 2)
    (strainLp Ω v.val.2)).trans ?_
  filter_upwards [strainLp_ae Ω v.val.2] with x hx
  exact congrArg cartesianFrobenius hx

theorem norm_strainProjection_le_frobenius {Ω : Set Cartesian} (v : VelocityJets Ω) :
    ‖strainLp Ω v.val.2‖ ≤ ‖frobeniusStrainProjection Ω v‖ := by
  apply Lp.norm_le_norm_of_ae_le
  change ∀ᵐ x ∂volume.restrict Ω, ‖(strainLp Ω v.val.2) x‖ ≤ ‖frobeniusStrainProjection Ω v x‖
  filter_upwards [strainLp_ae Ω v.val.2, frobeniusStrainProjection_ae v] with x hx hy
  rw [hx, hy]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    (opNorm_sq_le_cartesianFrobenius_sq _)

private theorem affine_eq_zero_of_ae_eq_zero_on_open {A : Cartesian →L[ℝ] Cartesian}
    {b : Cartesian} {O : Set Cartesian} (hO : IsOpen O) (hOne : O.Nonempty)
    (hZero : (fun x => A x + b) =ᵐ[volume.restrict O] (0 : Cartesian → Cartesian)) :
    A = 0 ∧ b = 0 := by
  have hEq : EqOn (fun x => A x + b) (0 : Cartesian → Cartesian) O :=
    Measure.eqOn_open_of_ae_eq hZero hO (A.continuous.add continuous_const).continuousOn
      continuous_zero.continuousOn
  obtain ⟨x, hx⟩ := hOne
  have hDeriv : HasFDerivAt (fun y => A y + b) A x := A.hasFDerivAt.add_const b
  have hLoc : (0 : Cartesian → Cartesian) =ᶠ[𝓝 x] (fun y => A y + b) := by
    filter_upwards [hO.mem_nhds hx] with y hy using (hEq hy).symm
  have hA : A = 0 := by
    simpa only [Pi.zero_def, fderiv_const_apply] using
      (hDeriv.congr_of_eventuallyEq hLoc).fderiv.symm
  exact ⟨hA, by simpa only [hA, zero_apply, zero_add, Pi.zero_apply] using hEq hx⟩

/-- A rigid velocity killed by the shift vanishes, since the shift is
strictly positive on a nonempty open subset of the cap. -/
theorem eq_zero_of_frobeniusStrain_and_shift_eq_zero {Ω O : Set Cartesian}
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω) (hO : IsOpen O) (hOne : O.Nonempty)
    (hSub : O ⊆ Ω) {ρ : Cartesian → ℝ}
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω))
    (hPos : ∀ x ∈ O, 0 < ρ x) (v : VelocityJets Ω)
    (hD : frobeniusStrainProjection Ω v = 0) (hR : shiftProjection hρ v = 0) : v = 0 := by
  have hD' := frobeniusStrainProjection_ae v
  rw [hD] at hD'
  have hStrain : ∀ᵐ x ∂volume.restrict Ω, strain (v.val.2 x) = 0 := by
    filter_upwards [hD'.symm.trans (Lp.coeFn_zero FrobeniusGradient 2 (volume.restrict Ω))]
      with x hx
    exact cartesianFrobenius.injective (hx.trans cartesianFrobenius.map_zero.symm)
  obtain ⟨A, b, _, hAffine, _⟩ := exists_rigid_of_weak_strain_zero hΩ hConn (Lp.memLp v.val.1)
    (Lp.memLp v.val.2) v.property hStrain
  have hR' := shiftProjection_ae hρ v
  rw [hR] at hR'
  have hShiftZero : ∀ᵐ x ∂volume.restrict Ω, Real.sqrt (ρ x) • v.val.1 x = 0 :=
    hR'.symm.trans (Lp.coeFn_zero Cartesian 2 (volume.restrict Ω))
  have hMeasure : (volume : Measure Cartesian).restrict O ≤ volume.restrict Ω :=
    Measure.restrict_mono hSub le_rfl
  have hAffineZero : (fun x => A x + b) =ᵐ[volume.restrict O] (0 : Cartesian → Cartesian) := by
    filter_upwards [ae_restrict_mem (μ := volume) hO.measurableSet, ae_mono hMeasure hAffine,
      ae_mono hMeasure hShiftZero] with x hx hAx hSx
    rw [hAx] at hSx
    exact (smul_eq_zero.mp hSx).resolve_left (ne_of_gt (Real.sqrt_pos.2 (hPos x hx)))
  obtain ⟨hA, hb⟩ := affine_eq_zero_of_ae_eq_zero_on_open hO hOne hAffineZero
  apply weakH1Jets_value_injective hΩ
  change v.val.1 = 0
  apply Lp.ext
  have hZero : (v.val.1 : Cartesian → Cartesian) =ᵐ[volume.restrict Ω] (0 : Cartesian → Cartesian) :=
    hAffine.mono fun x hx => by
      simpa only [hA, hb, zero_apply, add_zero, Pi.zero_apply] using hx
  exact hZero.trans (Lp.coeFn_zero Cartesian 2 (volume.restrict Ω)).symm

private theorem norm_frobenius_sq (A : Cartesian →L[ℝ] Cartesian) :
    ‖cartesianFrobenius A‖ ^ 2 = gradientDensity A := by
  rw [EuclideanSpace.real_norm_sq_eq, gradientDensity]
  change (∑ ij : Fin 3 × Fin 3, cartesianFrobenius A ij ^ 2) =
    ∑ j : Fin 3, ‖A (EuclideanSpace.single j 1)‖ ^ 2
  simp_rw [Fintype.sum_prod_type, cartesianFrobenius_apply, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_comm

theorem norm_frobeniusStrainProjection_sq {Ω : Set Cartesian} (v : VelocityJets Ω) :
    ‖frobeniusStrainProjection Ω v‖ ^ 2 = ∫ x in Ω, strainDensity (v.val.2 x) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [frobeniusStrainProjection_ae v] with x hx
  simp only [hx, real_inner_self_eq_norm_sq, norm_frobenius_sq, strainDensity]

theorem norm_shiftProjection_sq {Ω : Set Cartesian} {ρ : Cartesian → ℝ}
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω))
    (hNonneg : ∀ x, 0 ≤ ρ x) (v : VelocityJets Ω) :
    ‖shiftProjection hρ v‖ ^ 2 = ∫ x in Ω, ρ x * ‖v.val.1 x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [shiftProjection_ae hρ v] with x hx
  rw [hx, real_inner_self_eq_norm_sq, norm_smul, mul_pow,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hNonneg x)]

/-- The actual shifted Stokes quadratic energy controls the weak H¹ norm
on the cap, given the first Korn estimate and compact L² embedding. -/
theorem exists_physical_shifted_korn {Ω O : Set Cartesian} (hΩ : IsOpen Ω)
    (hConn : IsConnected Ω) (hO : IsOpen O) (hOne : O.Nonempty) (hSub : O ⊆ Ω)
    (hCompact : IsCompactOperator (velocityProjection Ω)) {ρ : Cartesian → ℝ}
    (hρ : MemLp (fun x => Real.sqrt (ρ x)) ⊤ (volume.restrict Ω))
    (hNonneg : ∀ x, 0 ≤ ρ x) (hPos : ∀ x ∈ O, 0 < ρ x)
    {η C : ℝ} (hη : 0 < η) (hC : 0 < C)
    (hFirst : ∀ v : VelocityJets Ω, ‖v.val.1‖ + ‖v.val.2‖ ≤
      C * (‖strainLp Ω v.val.2‖ + ‖v.val.1‖)) :
    ∃ c > 0, ∀ v : VelocityJets Ω, c * ‖v‖ ^ 2 ≤
      (2 * η) * (∫ x in Ω, strainDensity (v.val.2 x)) +
        ∫ x in Ω, ρ x * ‖v.val.1 x‖ ^ 2 := by
  have hKorn (v : VelocityJets Ω) :
      ‖v‖ ≤ C * (‖frobeniusStrainProjection Ω v‖ + ‖velocityProjection Ω v‖) := by
    calc
      ‖v‖ ≤ ‖v.val.1‖ + ‖v.val.2‖ := by
        change max ‖v.val.1‖ ‖v.val.2‖ ≤ ‖v.val.1‖ + ‖v.val.2‖
        exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
      _ ≤ C * (‖strainLp Ω v.val.2‖ + ‖v.val.1‖) := hFirst v
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (add_le_add (norm_strainProjection_le_frobenius v) le_rfl) hC.le
  obtain ⟨c, hc, hBound⟩ := exists_shifted_quadratic_coercivity (frobeniusStrainProjection Ω)
    (shiftProjection hρ) (velocityProjection Ω) hCompact hC (γ := 2 * η) (mul_pos (by norm_num) hη) hKorn
    (eq_zero_of_frobeniusStrain_and_shift_eq_zero hΩ hConn hO hOne hSub hρ hPos)
  exact ⟨c, hc, fun v => by
    simpa only [norm_frobeniusStrainProjection_sq, norm_shiftProjection_sq hρ hNonneg] using hBound v⟩

end

end DropFormation.Manuscript.AppA.Lemma05ShiftCoercivity
