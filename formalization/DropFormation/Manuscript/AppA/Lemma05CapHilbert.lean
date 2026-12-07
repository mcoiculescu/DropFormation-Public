import DropFormation.Manuscript.AppA.Lemma02WeakH1Closed
import DropFormation.Manuscript.AppA.Lemma02ZeroTrace
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Subspace
import Mathlib.MeasureTheory.Function.L2Space

/-!
# The physical Hilbert velocity space for Appendix A.5

The weak derivative graph on the cap is transported to the Hilbert
product of velocity and Frobenius-gradient L² spaces. It carries the
physical H¹ norm and allows arbitrary boundary traces.
-/

namespace DropFormation.Manuscript.AppA.Lemma05CapHilbert

open MeasureTheory Set
open Lemma01ZeroTraceGraph Lemma02WeakH1Closed Lemma03PhysicalGradient
open Lemma03LocalMollify Lemma03PhysicalH1
open scoped ENNReal InnerProductSpace

noncomputable section

local instance : Fact ((1 : ℝ≥0∞) ≤ 2) := ⟨by norm_num⟩

abbrev FrobeniusLp (Ω : Set Cartesian) := Lp FrobeniusGradient 2 (volume.restrict Ω)

abbrev OperatorGradientLp (Ω : Set Cartesian) :=
  Lp (Cartesian →L[ℝ] Cartesian) 2 (volume.restrict Ω)

abbrev CapJet (Ω : Set Cartesian) := WithLp 2 (VelocityLp Ω × FrobeniusLp Ω)

/-- The exact change from Frobenius entries to a Cartesian derivative on L². -/
def gradientLpEquiv (Ω : Set Cartesian) : FrobeniusLp Ω ≃L[ℝ] OperatorGradientLp Ω := by
  let F := cartesianFrobenius.toContinuousLinearMap
  let G := cartesianFrobenius.symm.toContinuousLinearMap
  let f := F.compLpL 2 (volume.restrict Ω)
  let g := G.compLpL 2 (volume.restrict Ω)
  refine ContinuousLinearEquiv.equivOfInverse g f ?_ ?_
  · intro A
    apply Lp.ext
    filter_upwards [F.coeFn_compLpL (p := 2) (g A), G.coeFn_compLpL (p := 2) A] with x hx hy
    change (f (g A)) x = A x
    rw [hx, hy]
    exact cartesianFrobenius.apply_symm_apply (A x)
  · intro D
    apply Lp.ext
    filter_upwards [G.coeFn_compLpL (p := 2) (f D), F.coeFn_compLpL (p := 2) D] with x hx hy
    change (g (f D)) x = D x
    rw [hx, hy]
    exact cartesianFrobenius.symm_apply_apply (D x)

theorem gradientLpEquiv_ae {Ω : Set Cartesian} (A : FrobeniusLp Ω) :
    gradientLpEquiv Ω A =ᵐ[volume.restrict Ω] fun x => cartesianFrobenius.symm (A x) :=
  cartesianFrobenius.symm.toContinuousLinearMap.coeFn_compLpL (p := 2) A

theorem gradientLpEquiv_symm_ae {Ω : Set Cartesian} (D : OperatorGradientLp Ω) :
    (gradientLpEquiv Ω).symm D =ᵐ[volume.restrict Ω] fun x => cartesianFrobenius (D x) :=
  cartesianFrobenius.toContinuousLinearMap.coeFn_compLpL (p := 2) D

def capAmbientEquiv (Ω : Set Cartesian) :
    CapJet Ω ≃L[ℝ] VelocityLp Ω × OperatorGradientLp Ω :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (VelocityLp Ω) (FrobeniusLp Ω)).trans
    ((ContinuousLinearEquiv.refl ℝ (VelocityLp Ω)).prodCongr (gradientLpEquiv Ω))

/-- All weak H¹ velocities on the cap in the Frobenius graph norm. -/
def capGraph (Ω : Set Cartesian) : Submodule ℝ (CapJet Ω) :=
  (weakH1Jets (F := Cartesian) volume Ω).comap (capAmbientEquiv Ω).toLinearMap

abbrev CapVelocity (Ω : Set Cartesian) := capGraph Ω

theorem isClosed_capGraph (Ω : Set Cartesian) : IsClosed (capGraph Ω : Set (CapJet Ω)) := by
  change IsClosed ((capAmbientEquiv Ω) ⁻¹'
    (weakH1Jets (F := Cartesian) volume Ω : Set (VelocityLp Ω × OperatorGradientLp Ω)))
  exact (isClosed_weakH1Jets (F := Cartesian) volume Ω).preimage (capAmbientEquiv Ω).continuous

instance completeSpace_capVelocity (Ω : Set Cartesian) : CompleteSpace (CapVelocity Ω) :=
  (isClosed_capGraph Ω).isComplete.completeSpace_coe

/-- The same weak velocities in the previously defined operator-gradient graph. -/
def toVelocityJets (Ω : Set Cartesian) : CapVelocity Ω ≃L[ℝ] VelocityJets Ω :=
  (capAmbientEquiv Ω).ofSubmodule' (weakH1Jets (F := Cartesian) volume Ω)

def velocityProjection (Ω : Set Cartesian) : CapVelocity Ω →L[ℝ] VelocityLp Ω :=
  (WithLp.fstL 2 ℝ (VelocityLp Ω) (FrobeniusLp Ω)).domRestrict (capGraph Ω)

def gradientProjection (Ω : Set Cartesian) : CapVelocity Ω →L[ℝ] FrobeniusLp Ω :=
  (WithLp.sndL 2 ℝ (VelocityLp Ω) (FrobeniusLp Ω)).domRestrict (capGraph Ω)

def operatorGradientProjection (Ω : Set Cartesian) :
    CapVelocity Ω →L[ℝ] OperatorGradientLp Ω :=
  (gradientLpEquiv Ω).toContinuousLinearMap.comp (gradientProjection Ω)

@[simp] theorem velocityProjection_apply {Ω : Set Cartesian} (w : CapVelocity Ω) :
    velocityProjection Ω w = (w : CapJet Ω).fst := rfl

@[simp] theorem gradientProjection_apply {Ω : Set Cartesian} (w : CapVelocity Ω) :
    gradientProjection Ω w = (w : CapJet Ω).snd := rfl

@[simp] theorem toVelocityJets_fst {Ω : Set Cartesian} (w : CapVelocity Ω) :
    (toVelocityJets Ω w).val.1 = velocityProjection Ω w := rfl

@[simp] theorem toVelocityJets_snd {Ω : Set Cartesian} (w : CapVelocity Ω) :
    (toVelocityJets Ω w).val.2 = operatorGradientProjection Ω w := rfl

theorem weakDerivative {Ω : Set Cartesian} (w : CapVelocity Ω) :
    WeakDerivative volume Ω (velocityProjection Ω w) (operatorGradientProjection Ω w) :=
  (toVelocityJets Ω w).property

theorem weakDerivative_frobenius {Ω : Set Cartesian} (w : CapVelocity Ω) :
    WeakDerivative volume Ω (velocityProjection Ω w)
      (fun x => cartesianFrobenius.symm (gradientProjection Ω w x)) :=
  weakDerivative_congr (weakDerivative w) (Filter.EventuallyEq.rfl)
    (gradientLpEquiv_ae (gradientProjection Ω w))

theorem gradientProjection_ae {Ω : Set Cartesian} (w : CapVelocity Ω) :
    gradientProjection Ω w =ᵐ[volume.restrict Ω]
      fun x => cartesianFrobenius (operatorGradientProjection Ω w x) := by
  have h := gradientLpEquiv_symm_ae (operatorGradientProjection Ω w)
  change (gradientLpEquiv Ω).symm (gradientLpEquiv Ω (gradientProjection Ω w)) =ᵐ[_] _ at h
  simpa only [ContinuousLinearEquiv.symm_apply_apply] using h

/-- The scalar L² class of the physical weak divergence. -/
def divergence (Ω : Set Cartesian) : CapVelocity Ω →L[ℝ] Lemma02ZeroTrace.ScalarLp Ω :=
  (Lemma02ZeroTrace.divergenceLp Ω).comp (operatorGradientProjection Ω)

theorem divergence_ae {Ω : Set Cartesian} (w : CapVelocity Ω) :
    divergence Ω w =ᵐ[volume.restrict Ω]
      fun x => DropFormation.divergenceOf (operatorGradientProjection Ω w x) :=
  Lemma02ZeroTrace.divergenceLp_ae Ω (operatorGradientProjection Ω w)

theorem norm_sq_eq {Ω : Set Cartesian} (w : CapVelocity Ω) :
    ‖w‖ ^ 2 = ‖velocityProjection Ω w‖ ^ 2 + ‖gradientProjection Ω w‖ ^ 2 :=
  WithLp.prod_norm_sq_eq_of_L2 (w : CapJet Ω)

private theorem lp_norm_sq_eq_integral {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {Ω : Set Cartesian} (u : Lp F 2 (volume.restrict Ω)) :
    ‖u‖ ^ 2 = ∫ x in Ω, ‖u x‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

theorem norm_sq_eq_integral {Ω : Set Cartesian} (w : CapVelocity Ω) :
    ‖w‖ ^ 2 = ∫ x in Ω, ‖velocityProjection Ω w x‖ ^ 2 + ‖gradientProjection Ω w x‖ ^ 2 := by
  have hVelocity := Lp.memLp (velocityProjection Ω w)
  have hGradient := Lp.memLp (gradientProjection Ω w)
  calc
    ‖w‖ ^ 2 = ‖velocityProjection Ω w‖ ^ 2 + ‖gradientProjection Ω w‖ ^ 2 := norm_sq_eq w
    _ = (∫ x in Ω, ‖velocityProjection Ω w x‖ ^ 2) + (∫ x in Ω, ‖gradientProjection Ω w x‖ ^ 2) :=
      congrArg₂ (· + ·) (lp_norm_sq_eq_integral (velocityProjection Ω w))
        (lp_norm_sq_eq_integral (gradientProjection Ω w))
    _ = _ := (integral_add
      ((memLp_two_iff_integrable_sq_norm hVelocity.aestronglyMeasurable).mp hVelocity)
      ((memLp_two_iff_integrable_sq_norm hGradient.aestronglyMeasurable).mp hGradient)).symm

theorem norm_toVelocityJets_le {Ω : Set Cartesian} (w : CapVelocity Ω) :
    ‖toVelocityJets Ω w‖ ≤ ‖w‖ := by
  have hD : ‖operatorGradientProjection Ω w‖ ≤ ‖gradientProjection Ω w‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [gradientProjection_ae w] with x hx
    rw [hx]
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
      (opNorm_sq_le_cartesianFrobenius_sq _)
  have hV : ‖velocityProjection Ω w‖ ≤ ‖w‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [norm_sq_eq]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hG : ‖gradientProjection Ω w‖ ≤ ‖w‖ := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [norm_sq_eq]
    exact le_add_of_nonneg_left (sq_nonneg _)
  change max ‖velocityProjection Ω w‖ ‖operatorGradientProjection Ω w‖ ≤ ‖w‖
  exact max_le hV (hD.trans hG)

/-- The max norm used in Appendix A.2 loses at most a factor of two
when the shifted Korn estimate is transported to the Hilbert graph. -/
theorem norm_le_two_norm_toVelocityJets {Ω : Set Cartesian} (w : CapVelocity Ω) :
    ‖w‖ ≤ 2 * ‖toVelocityJets Ω w‖ := by
  have hG : ‖gradientProjection Ω w‖ ≤ Real.sqrt 3 * ‖operatorGradientProjection Ω w‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [gradientProjection_ae w] with x hx
    rw [hx]
    apply (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (by decide : (2 : ℕ) ≠ 0)).mp
    rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    exact cartesianFrobenius_sq_le_three_opNorm_sq _
  have hV : ‖velocityProjection Ω w‖ ≤ ‖toVelocityJets Ω w‖ := le_max_left _ _
  have hD : ‖operatorGradientProjection Ω w‖ ≤ ‖toVelocityJets Ω w‖ := le_max_right _ _
  have hG' := hG.trans (mul_le_mul_of_nonneg_left hD (Real.sqrt_nonneg 3))
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
    (by decide : (2 : ℕ) ≠ 0)).mp
  calc
    ‖w‖ ^ 2 = ‖velocityProjection Ω w‖ ^ 2 + ‖gradientProjection Ω w‖ ^ 2 := norm_sq_eq w
    _ ≤ ‖toVelocityJets Ω w‖ ^ 2 + (Real.sqrt 3 * ‖toVelocityJets Ω w‖) ^ 2 :=
      add_le_add (pow_le_pow_left₀ (norm_nonneg _) hV _) (pow_le_pow_left₀ (norm_nonneg _) hG' _)
    _ = (2 * ‖toVelocityJets Ω w‖) ^ 2 := by
      simp only [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
      ring

end

end DropFormation.Manuscript.AppA.Lemma05CapHilbert
