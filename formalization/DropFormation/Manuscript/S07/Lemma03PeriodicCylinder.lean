import DropFormation.Manuscript.S07.Lemma02Core
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma03CylinderSpaces
import DropFormation.Manuscript.S07.Lemma03Statement
import DropFormation.Manuscript.S07.Prop01AxialDerivative
import DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge
import DropFormation.Manuscript.AppC.Prop01Perturbation
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Fixed-cylinder Stokes graph operator and linearization for Lemma 7.3

Proves:
1. `ell_eq_zero_of_capillary`: the augmented multiplier vanishes (`ℓ = 0`) for the
   pure capillary traction load `-γ κ_h n_h`.
2. Axial lifting to `TubeJetTuple`, `TubeJetTuple L 1 ν` bilinear multiplication, and
   analyticity of `1 / h`, `(1 + (h')^2)^a`, `κ_h`, and the capillary wall profile near any
   positive `h₀ : LittleHolder L 3 ν`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter MeasureTheory Set
open scoped Topology ContDiff BigOperators InnerProductSpace Classical

noncomputable section

namespace DropFormation.Manuscript.S07.Lemma03PeriodicCylinder

open AppA.Lemma05Statement AppA.Lemma05LittleHolderBridge
open AppC.Prop01CylinderHolder AppC.Prop01GraphChange AppC.Prop01GraphBoundary
open AppC.Lemma02Stress (frobeniusPairing)
open AppC.Prop01Perturbation
open Lemma02Statement Lemma02HolderBridge Lemma02ClassicalWeak
open Lemma03HolderProduct Lemma03CylinderSpaces Lemma03Statement
open Prop01AxialDerivative

/-! ### 1. Vanishing multiplier `ℓ = 0` for pure capillary traction -/

/-- Pure capillary wall traction `-γ κ_h n_h` on `PeriodicSpace L`. -/
def capillaryWall {L : ℝ} (γ : ℝ) (h : AddCircle L → ℝ) : PeriodicSpace L → Cartesian :=
  fun q ↦ Quotient.liftOn q.2
    (fun z ↦ (-γ * curvature h z) • outwardNormal h q.1 z)
    (fun a b hab ↦ by
      obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
      have hba : b = a + (m : ℝ) * L := by
        have hsm : m • L = -a + b := hm
        linarith [show (m • L : ℝ) = (m : ℝ) * L from by rw [zsmul_eq_mul]]
      have hKap := (curvature_periodic h).zsmul m a
      have hNorm := (outwardNormal_periodic h q.1).zsmul m a
      rw [zsmul_eq_mul] at hKap hNorm
      rw [hba, hKap, hNorm])

@[simp] theorem capillaryWall_liftField {L : ℝ} (γ : ℝ) (h : AddCircle L → ℝ) (x : Cartesian) :
    liftField L (capillaryWall γ h) x =
      (-γ * curvature h (x 2)) • outwardNormal h (periodicProjection L x).1 (x 2) := rfl

theorem wallPullback_capillaryWall {L : ℝ} (γ : ℝ) {h : AddCircle L → ℝ} (hp : ∀ z, 0 < h z)
    (θ z : ℝ) :
    wallPullback L h (capillaryWall γ h) (θ, z) =
      (-γ * graphCurvature (liftCircle L h) z) • wallNormal (liftCircle L h) θ z := by
  have hhPos : 0 < liftCircle L h z := hp (z : AddCircle L)
  have hProj1 : (periodicProjection L (wallParam (liftCircle L h) θ z)).1 =
      WithLp.toLp 2 ![liftCircle L h z * Real.cos θ, liftCircle L h z * Real.sin θ] := rfl
  have hProj2 : (wallParam (liftCircle L h) θ z) 2 = z := rfl
  change liftField L (capillaryWall γ h) (wallParam (liftCircle L h) θ z) = _
  rw [capillaryWall_liftField, hProj1, hProj2, wallNormal_liftCircle h hhPos θ,
    graphCurvature_liftCircle]

theorem tubeWallPairing_capillary_axial {L : ℝ} [Fact (0 < L)] (γ : ℝ) {h : AddCircle L → ℝ}
    (hh2 : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    tubeWallPairing L h (liftField L (capillaryWall γ h))
      (liftField L (fun _ ↦ EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) = 0 := by
  have hL : (0 : ℝ) < L := Fact.out
  have hpR : ∀ z : ℝ, 0 < liftCircle L h z := fun z ↦ hp (z : AddCircle L)
  let e₂ : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hPoint (z θ : ℝ) :
      ⟪liftField L (capillaryWall γ h) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])), e₂⟫_ℝ *
          (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2)) =
        γ * axialDensity 1 (1 / 3 : ℝ) (liftCircle L h) z := by
    have hEqPt : tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) = wallParam (liftCircle L h) θ z := by
      ext i; fin_cases i <;> rfl
    rw [hEqPt]
    change ⟪wallPullback L h (capillaryWall γ h) (θ, z), e₂⟫_ℝ *
        (liftCircle L h z * normalFactor (liftCircle L h) z) = _
    rw [wallPullback_capillaryWall γ hp θ z, inner_smul_left]
    have hIn : ⟪wallNormal (liftCircle L h) θ z, e₂⟫_ℝ =
        -(deriv (liftCircle L h) z) / normalFactor (liftCircle L h) z := by
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      simp [e₂, wallNormal_axial]
    rw [hIn, RCLike.conj_to_real]
    have hNne : normalFactor (liftCircle L h) z ≠ 0 := (normalFactor_pos (liftCircle L h) z).ne'
    have hAx : axialDensity 1 (1 / 3 : ℝ) (liftCircle L h) z =
        liftCircle L h z * deriv (liftCircle L h) z * graphCurvature (liftCircle L h) z := by
      unfold axialDensity
      ring
    rw [hAx]
    field_simp [hNne]
  unfold tubeWallPairing
  have hInner (z : ℝ) :
      (∫ θ in Ico 0 (2 * Real.pi),
        ⟪liftField L (capillaryWall γ h) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
            liftField L (fun _ ↦ e₂) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
          (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2))) =
        (2 * Real.pi) * (γ * axialDensity 1 (1 / 3 : ℝ) (liftCircle L h) z) := by
    calc
      (∫ θ in Ico 0 (2 * Real.pi),
          ⟪liftField L (capillaryWall γ h) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])), e₂⟫_ℝ *
            (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2)))
          = ∫ _θ in Ico 0 (2 * Real.pi), γ * axialDensity 1 (1 / 3 : ℝ) (liftCircle L h) z := by
              refine setIntegral_congr_fun measurableSet_Ico fun θ _ ↦ hPoint z θ
      _ = (volume (Ico (0 : ℝ) (2 * Real.pi))).toReal *
            (γ * axialDensity 1 (1 / 3 : ℝ) (liftCircle L h) z) := setIntegral_const _
      _ = (2 * Real.pi) * (γ * axialDensity 1 (1 / 3 : ℝ) (liftCircle L h) z) := by
          rw [Real.volume_Ico, ENNReal.toReal_ofReal (by linarith [Real.pi_pos]), sub_zero]
  calc
    (∫ z in Ico 0 L, ∫ θ in Ico 0 (2 * Real.pi),
        ⟪liftField L (capillaryWall γ h) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z])),
            liftField L (fun _ ↦ e₂) (tubeWallPoint L h (WithLp.toLp 2 ![θ, z]))⟫_ℝ *
          (liftCircle L h z * Real.sqrt (1 + deriv (liftCircle L h) z ^ 2)))
        = ∫ z in Ico 0 L, (2 * Real.pi) * (γ * axialDensity 1 (1 / 3 : ℝ) (liftCircle L h) z) := by
            refine setIntegral_congr_fun measurableSet_Ico fun z _ ↦ hInner z
    _ = ((2 * Real.pi) * γ) * ∫ z in (0 : ℝ)..L, axialDensity 1 (1 / 3 : ℝ) (liftCircle L h) z := by
          simp_rw [← mul_assoc]
          rw [integral_const_mul, intervalIntegral.integral_of_le hL.le,
            MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ico_eq_integral_Ioo]
    _ = ((2 * Real.pi) * γ) *
          (axialPrimitive 1 (1 / 3 : ℝ) (liftCircle L h) L -
            axialPrimitive 1 (1 / 3 : ℝ) (liftCircle L h) 0) := by
          rw [integral_axialDensity_eq_sub 1 (1 / 3) 0 L hh2 hpR]
    _ = 0 := by
          have hPer0 := liftCircle_periodic h 0
          have hPerD : deriv (liftCircle L h) (0 + L) = deriv (liftCircle L h) 0 := by
            have hSh : (fun w ↦ liftCircle L h (w + L)) = liftCircle L h :=
              funext (liftCircle_periodic h)
            have := deriv_comp_add_const (liftCircle L h) L 0
            rw [hSh] at this
            exact this.symm
          rw [zero_add] at hPer0 hPerD
          have hNormEq : normalFactor (liftCircle L h) L = normalFactor (liftCircle L h) 0 := by
            simp [normalFactor, hPerD]
          have hPrim : axialPrimitive 1 (1 / 3 : ℝ) (liftCircle L h) L =
              axialPrimitive 1 (1 / 3 : ℝ) (liftCircle L h) 0 := by
            simp [axialPrimitive, hPer0, hNormEq]
          rw [hPrim, sub_self, mul_zero]

theorem integral_one_fundamentalTube_pos {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh1 : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    0 < ∫ _x in fundamentalTube h, (1 : ℝ) := by
  have hL : (0 : ℝ) < L := Fact.out
  rw [integral_fundamentalTube_eq_cylMap hh1 hp continuousOn_const]
  have hInner (z : ℝ) :
      (∫ _θ in (0 : ℝ)..(2 * Real.pi), ∫ s in (0 : ℝ)..1, s * (liftCircle L h z) ^ 2 * 1) =
        Real.pi * (liftCircle L h z) ^ 2 := by
    have hS : (∫ s in (0 : ℝ)..1, s * (liftCircle L h z) ^ 2 * 1) = (liftCircle L h z) ^ 2 / 2 := by
      calc
        (∫ s in (0 : ℝ)..1, s * (liftCircle L h z) ^ 2 * 1)
            = (∫ s in (0 : ℝ)..1, s) * (liftCircle L h z) ^ 2 := by
                simp_rw [mul_one]
                exact intervalIntegral.integral_mul_const _ _
        _ = (1 / 2 : ℝ) * (liftCircle L h z) ^ 2 := by
            rw [integral_id]; norm_num
        _ = (liftCircle L h z) ^ 2 / 2 := by ring
    simp_rw [hS, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    ring
  simp_rw [hInner]
  have hcCont : Continuous (fun z ↦ Real.pi * (liftCircle L h z) ^ 2) :=
    continuous_const.mul (hh1.continuous.pow 2)
  have hPosAt : 0 < Real.pi * (liftCircle L h (L / 2)) ^ 2 := by
    have := hp ((L / 2 : ℝ) : AddCircle L)
    positivity
  exact intervalIntegral.integral_pos hL hcCont.continuousOn
    (fun z _ ↦ by positivity) ⟨L / 2, ⟨by linarith, by linarith⟩, hPosAt⟩

/-- The augmented Stokes multiplier vanishes (`ℓ = 0`) for the pure capillary load. -/
theorem ell_eq_zero_of_capillary {L : ℝ} [Fact (0 < L)] {η γ : ℝ} (_hη : 0 < η)
    {h : AddCircle L → ℝ} (hh2 : ContDiff ℝ 2 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {u : Velocity L} {p : Pressure L} {ℓ : ℝ}
    (hSol : IsAugmentedStokesSolution η h 0 0 (capillaryWall γ h) 0 u p ℓ) :
    ℓ = 0 := by
  let e₂ : Cartesian := EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  let ψ : PeriodicSpace L → Cartesian := fun _ ↦ e₂
  let f_tot : Velocity L := fun _ ↦ ℓ • e₂
  have hh1 : ContDiff ℝ 1 (liftCircle L h) := hh2.of_le (by norm_num)
  have hbCont : ContinuousOn (wallPullback L h (capillaryWall γ h)) univ := by
    have hEq : wallPullback L h (capillaryWall γ h) = fun q : ℝ × ℝ ↦
        (-γ * graphCurvature (liftCircle L h) q.2) • wallNormal (liftCircle L h) q.1 q.2 := by
      ext ⟨θ, z⟩ i; exact congrArg (fun v : Cartesian ↦ v i) (wallPullback_capillaryWall γ hp θ z)
    rw [hEq]
    have hD1 : Continuous (deriv (liftCircle L h)) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hh2 |>.2.2).continuous
    have hD2 : Continuous (deriv (deriv (liftCircle L h))) :=
      ((contDiff_succ_iff_deriv (n := 1)).mp hh2 |>.2.2).continuous_deriv_one
    have hN : Continuous (normalFactor (liftCircle L h)) :=
      (continuous_const.add (hD1.pow 2)).sqrt
    have hNne : ∀ z, normalFactor (liftCircle L h) z ≠ 0 :=
      fun z ↦ (normalFactor_pos (liftCircle L h) z).ne'
    have hKap : Continuous (graphCurvature (liftCircle L h)) :=
      (continuous_const.div (hh1.continuous.mul hN)
        (fun z ↦ mul_ne_zero (hp (z : AddCircle L)).ne' (hNne z))).sub
        (hD2.div (hN.pow 3) (fun z ↦ pow_ne_zero 3 (hNne z)))
    have hNorm : Continuous (fun q : ℝ × ℝ ↦ wallNormal (liftCircle L h) q.1 q.2) := by
      refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
      fin_cases i
      · exact (Real.continuous_cos.comp continuous_fst).div (hN.comp continuous_snd) fun q ↦ hNne q.2
      · exact (Real.continuous_sin.comp continuous_fst).div (hN.comp continuous_snd) fun q ↦ hNne q.2
      · exact (hD1.comp continuous_snd).neg.div (hN.comp continuous_snd) fun q ↦ hNne q.2
    exact ((continuous_const.mul (hKap.comp continuous_snd)).smul hNorm).continuousOn
  have hIBP := stress_ibp_on_fundamentalTube hh2 hp η hSol.velocityInterior hSol.velocityClosure
    hSol.pressureInterior hSol.pressureClosure (d := 0) contDiffOn_const (dGrad := fun _ ↦ 0)
    continuousOn_const
    (fun x _ ↦ by
      unfold gradientWithin
      change (InnerProductSpace.toDual ℝ Cartesian).symm
          (fderivWithin ℝ (fun _ : Cartesian ↦ (0 : ℝ)) (liftedTube h) x) = 0
      rw [fderivWithin_const_apply, map_zero])
    (f_tot := f_tot) continuousOn_const
    (fun x hx ↦ by
      simpa [f_tot, liftField] using hSol.momentum x hx)
    (fun x hx ↦ by simpa [liftField] using hSol.incompressible x hx)
    hbCont hSol.traction (ψ := ψ) contDiffOn_const
  have hLhsZero :
      (∫ x in fundamentalTube h,
          frobeniusPairing (stress η (liftField L p x)
              (fderivWithin ℝ (liftField L u) (liftedTube h) x))
            (fderivWithin ℝ (liftField L ψ) (liftedTube h) x)) = 0 := by
    have hZero (x : Cartesian) :
        frobeniusPairing (stress η (liftField L p x)
            (fderivWithin ℝ (liftField L u) (liftedTube h) x))
          (fderivWithin ℝ (liftField L ψ) (liftedTube h) x) = 0 := by
      have : liftField L ψ = fun _ ↦ e₂ := rfl
      rw [this, fderivWithin_const_apply]
      simp [frobeniusPairing]
    simp_rw [hZero, integral_zero]
  have hVolPos : 0 < ∫ _x in fundamentalTube h, (1 : ℝ) := integral_one_fundamentalTube_pos hh1 hp
  have hRhs :
      (∫ x in fundamentalTube h, ⟪liftField L f_tot x - η • (0 : Cartesian), liftField L ψ x⟫_ℝ) =
        ℓ * ∫ _x in fundamentalTube h, (1 : ℝ) := by
    have hPt (x : Cartesian) :
        ⟪liftField L f_tot x - η • (0 : Cartesian), liftField L ψ x⟫_ℝ = ℓ := by
      have he2Norm : ⟪e₂, e₂⟫_ℝ = 1 := by
        simp [e₂]
      change ⟪ℓ • e₂ - η • 0, e₂⟫_ℝ = ℓ
      rw [smul_zero, sub_zero, inner_smul_left, RCLike.conj_to_real, he2Norm, mul_one]
    simp_rw [hPt, integral_const, smul_eq_mul, mul_comm _ ℓ]
    congr 1
    simp
  rw [hLhsZero, hRhs, tubeWallPairing_capillary_axial γ hh2 hp, add_zero] at hIBP
  exact (mul_eq_zero.mp hIBP.symm).resolve_right hVolPos.ne'

/-! ### 2. Axial lifting, `TubeJetTuple 1` algebra, and basepoint analyticity -/

private theorem circleJet_zero_fun (L : ℝ) (j : ℕ) (z : ℝ) :
    circleJet L j (0 : AddCircle L → ℝ) z = 0 := by
  change iteratedDeriv j (fun _ : ℝ ↦ (0 : ℝ)) z = 0
  induction j generalizing z with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ']; simp [ih]

private def derivProf {L : ℝ} (f : AddCircle L → ℝ) : AddCircle L → ℝ :=
  profileOfPeriodic (circleJet L 1 f) (circleJet_periodic L 1 f)

private theorem liftCircle_derivProf {L : ℝ} (f : AddCircle L → ℝ) :
    liftCircle L (derivProf f) = deriv (liftCircle L f) := by
  rw [derivProf, liftCircle_profileOfPeriodic, circleJet, iteratedDeriv_one]

private theorem circleJet_derivProf {L : ℝ} (j : ℕ) (f : AddCircle L → ℝ) (z : ℝ) :
    circleJet L j (derivProf f) z = circleJet L (j + 1) f z := by
  simp only [circleJet, liftCircle_derivProf, iteratedDeriv_succ']

private theorem derivProf_zero {L : ℝ} : derivProf (L := L) 0 = 0 := by
  funext z
  refine Quotient.inductionOn z fun x ↦ ?_
  change iteratedDeriv 1 (fun _ : ℝ ↦ (0 : ℝ)) x = 0
  simp

private theorem holderEDist_derivProf_le {L α : ℝ} {k : ℕ} (f g : AddCircle L → ℝ) :
    holderEDist L k α (derivProf f) (derivProf g) ≤ holderEDist L (k + 1) α f g := by
  have hjet : holderJetEDist L k (derivProf f) (derivProf g) ≤ holderJetEDist L (k + 1) f g := by
    unfold holderJetEDist
    simp only [circleJet_derivProf]
    conv_rhs => rw [Finset.sum_range_succ']
    exact le_self_add
  have hinc : holderIncrementEDist L k α (derivProf f) (derivProf g) =
      holderIncrementEDist L (k + 1) α f g := by
    unfold holderIncrementEDist
    congr 1; funext x; congr 1; funext y
    split_ifs
    · rfl
    · congr 1
      change edist (circleJet L k (derivProf f) x - circleJet L k (derivProf f) y)
          (circleJet L k (derivProf g) x - circleJet L k (derivProf g) y) =
        edist (circleJet L (k + 1) f x - circleJet L (k + 1) f y)
          (circleJet L (k + 1) g x - circleJet L (k + 1) g y)
      simp only [circleJet_derivProf]
  exact add_le_add hjet hinc.le

private def holderProfileDerivLinear (L : ℝ) (k : ℕ) (α : ℝ) :
    HolderProfile L (k + 1) α →ₗ[ℝ] HolderProfile L k α where
  toFun f := ⟨derivProf f.val,
    by
      rw [liftCircle_derivProf]
      exact (contDiff_succ_iff_deriv.mp f.property.1).2.2,
    by
      have h := holderEDist_derivProf_le (k := k) (α := α) f.val 0
      rw [derivProf_zero (L := L)] at h
      exact ne_top_of_le_ne_top f.property.2 h⟩
  map_add' f g := Subtype.ext (funext fun z ↦ Quotient.inductionOn z fun x ↦ by
    change liftCircle L (derivProf (f + g).val) x =
      liftCircle L (derivProf f.val) x + liftCircle L (derivProf g.val) x
    rw [liftCircle_derivProf, liftCircle_derivProf, liftCircle_derivProf]
    have hf1 : DifferentiableAt ℝ (liftCircle L f.val) x := f.property.1.differentiable (by simp) x
    have hg1 : DifferentiableAt ℝ (liftCircle L g.val) x := g.property.1.differentiable (by simp) x
    have hEq : liftCircle L (f + g).val = liftCircle L f.val + liftCircle L g.val := rfl
    rw [hEq, deriv_add hf1 hg1])
  map_smul' r f := Subtype.ext (funext fun z ↦ Quotient.inductionOn z fun x ↦ by
    change liftCircle L (derivProf (r • f).val) x = r * liftCircle L (derivProf f.val) x
    rw [liftCircle_derivProf, liftCircle_derivProf]
    have hf1 : DifferentiableAt ℝ (liftCircle L f.val) x := f.property.1.differentiable (by simp) x
    have hEq : liftCircle L (r • f).val = r • liftCircle L f.val := rfl
    rw [hEq, deriv_const_smul r hf1, smul_eq_mul])

/-- Axial derivative on `HolderProfile`: `HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α`. -/
def holderProfileDerivCLM (L : ℝ) (k : ℕ) (α : ℝ) :
    HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α :=
  (holderProfileDerivLinear L k α).mkContinuous 1 fun f ↦ by
    rw [one_mul]
    change (holderEDist L k α (derivProf f.val) 0).toReal ≤ (holderEDist L (k + 1) α f.val 0).toReal
    have h := holderEDist_derivProf_le (k := k) (α := α) f.val 0
    rw [derivProf_zero (L := L)] at h
    exact ENNReal.toReal_mono f.property.2 h

@[simp] theorem liftCircle_holderProfileDerivCLM {L α : ℝ} {k : ℕ} (f : HolderProfile L (k + 1) α) :
    liftCircle L (holderProfileDerivCLM L k α f) = deriv (liftCircle L f) :=
  liftCircle_derivProf f.val

/-- Embedding `HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α`. -/
def holderProfileLowerCLM {L : ℝ} (hL : 0 < L) (k : ℕ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    HolderProfile L (k + 1) α →L[ℝ] HolderProfile L k α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ HolderProfile.ofContDiffSucc hL hα₀ hα₁ f.property.1
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
    ((k : ℝ) + 3)
    (fun f ↦ by
      change (holderEDist L k α f.val 0).toReal ≤ ((k : ℝ) + 3) * ‖f‖
      have hB : holderEDist L k α f.val 0 ≤ ENNReal.ofReal (((k : ℝ) + 3) * ‖f‖) := by
        apply holderEDist_le_of_jet_bounds (k := k) hα₀ hα₁ f.property.1
          (contDiff_const (c := (0 : ℝ))) (norm_nonneg _)
        intro j hj z
        rw [circleJet_zero_fun, sub_zero]
        exact abs_circleJet_le_norm f hj z
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hB).trans_eq
        (ENNReal.toReal_ofReal (by positivity)))

@[simp] theorem holderProfileLowerCLM_apply {L : ℝ} (hL : 0 < L) {k : ℕ} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (f : HolderProfile L (k + 1) α) (z : AddCircle L) :
    holderProfileLowerCLM hL k hα₀ hα₁ f z = f z := rfl

/-- Embedding `LittleHolder L k α →L[ℝ] HolderProfile L k α`. -/
def littleToHolderCLM (L : ℝ) (k : ℕ) (α : ℝ) :
    LittleHolder L k α →L[ℝ] HolderProfile L k α :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ f.val
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun f ↦ by rw [one_mul]; rfl)

@[simp] theorem littleToHolderCLM_apply {L α : ℝ} {k : ℕ} (f : LittleHolder L k α) :
    littleToHolderCLM L k α f = f.val := rfl

private theorem holderProfile_cyl_increment {L ν : ℝ}
    (hν₀ : 0 ≤ ν) (f : HolderProfile L 0 ν) (x y : ↥cylinderClosure) :
    |liftCircle L f (x.1 2) - liftCircle L f (y.1 2)| ≤ ‖f‖ * dist x y ^ ν := by
  have hSub := abs_circleJet_sub_le_norm f (x.1 2) (y.1 2)
  change |liftCircle L f (x.1 2) - liftCircle L f (y.1 2)| ≤ _ at hSub
  have hDist : dist ((x.1 2 : ℝ) : AddCircle L) ((y.1 2 : ℝ) : AddCircle L) ≤ dist x y := by
    have hQ : dist ((x.1 2 : ℝ) : AddCircle L) ((y.1 2 : ℝ) : AddCircle L) ≤ |x.1 2 - y.1 2| := by
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub]
      exact (QuotientAddGroup.norm_mk_le_norm).trans_eq (Real.norm_eq_abs _)
    have hCoord : |x.1 2 - y.1 2| ≤ dist x y := by
      change ‖x.1 2 - y.1 2‖ ≤ dist x.1 y.1
      rw [dist_eq_norm]
      simpa using PiLp.norm_apply_le (x.1 - y.1) 2
    exact hQ.trans hCoord
  have hPow : dist ((x.1 2 : ℝ) : AddCircle L) ((y.1 2 : ℝ) : AddCircle L) ^ ν ≤ dist x y ^ ν :=
    Real.rpow_le_rpow dist_nonneg hDist hν₀
  exact hSub.trans (mul_le_mul_of_nonneg_left hPow (norm_nonneg f))

/-- Lift `HolderProfile L 0 ν` into `CylinderHolder ν ℝ` along `x ↦ x 2`. -/
def axialLiftCyl0CLM (L : ℝ) {ν : ℝ} (hν₀ : 0 ≤ ν) :
    HolderProfile L 0 ν →L[ℝ] CylinderHolder ν ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f ↦
        CylinderHolder.ofBounds
          (show Continuous (fun x : ↥cylinderClosure ↦ liftCircle L f (x.1 2)) from
            f.property.1.continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val))
          ‖f‖ ‖f‖ (norm_nonneg f) (norm_nonneg f)
          (fun x ↦ by
            change ‖liftCircle L f (x.1 2)‖ ≤ ‖f‖
            rw [Real.norm_eq_abs]
            simpa only [circleJet, iteratedDeriv_zero] using abs_circleJet_le_norm f le_rfl (x.1 2))
          (fun x y ↦ by
            change ‖liftCircle L f (x.1 2) - liftCircle L f (y.1 2)‖ ≤ ‖f‖ * dist x y ^ ν
            simpa only [Real.norm_eq_abs] using holderProfile_cyl_increment hν₀ f x y)
      map_add' := fun f g ↦ by ext x; rfl
      map_smul' := fun r f ↦ by ext x; rfl }
    2
    (fun f ↦ by
      have h := CylinderHolder.norm_ofBounds_le
        (show Continuous (fun x : ↥cylinderClosure ↦ liftCircle L f (x.1 2)) from
          f.property.1.continuous.comp ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).continuous.comp continuous_subtype_val))
        ‖f‖ ‖f‖ (norm_nonneg f) (norm_nonneg f)
        (fun x ↦ by
          change ‖liftCircle L f (x.1 2)‖ ≤ ‖f‖
          rw [Real.norm_eq_abs]
          simpa only [circleJet, iteratedDeriv_zero] using abs_circleJet_le_norm f le_rfl (x.1 2))
        (fun x y ↦ by
          change ‖liftCircle L f (x.1 2) - liftCircle L f (y.1 2)‖ ≤ ‖f‖ * dist x y ^ ν
          simpa only [Real.norm_eq_abs] using holderProfile_cyl_increment hν₀ f x y)
      exact h.trans_eq (by ring))

@[simp] theorem axialLiftCyl0CLM_apply {L ν : ℝ} (hν₀ : 0 ≤ ν) (f : HolderProfile L 0 ν)
    (x : ↥cylinderClosure) : axialLiftCyl0CLM L hν₀ f x = liftCircle L f (x.1 2) := rfl

private def const0Jet0CLM : ℝ →L[ℝ] SpatialJet Cartesian ℝ 0 :=
  (continuousMultilinearCurryFin0 ℝ Cartesian ℝ).symm.toLinearIsometry.toContinuousLinearMap

private def proj2Jet1CLM : ℝ →L[ℝ] SpatialJet Cartesian ℝ 1 :=
  LinearMap.mkContinuous
    { toFun := fun r ↦ (continuousMultilinearCurryFin1 ℝ Cartesian ℝ).symm (r • EuclideanSpace.proj (2 : Fin 3))
      map_add' := fun a b ↦ by ext v; change (a + b) * v 0 2 = a * v 0 2 + b * v 0 2; ring
      map_smul' := fun r a ↦ by ext v; change (r * a) * v 0 2 = r * (a * v 0 2); ring }
    1
    (fun r ↦ by
      rw [one_mul]
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg r) fun v ↦ ?_
      change ‖r * v 0 2‖ ≤ ‖r‖ * ∏ i : Fin 1, ‖v i‖
      rw [Fin.prod_univ_one, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (by simpa using PiLp.norm_apply_le (v 0) 2) (abs_nonneg r))

/-- Lift `HolderProfile L 1 ν` into `TubeJetTuple L 1 ν ℝ` along `x ↦ x 2`. -/
def axialLiftTube1CLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →L[ℝ] TubeJetTuple L 1 ν ℝ :=
  let hL : 0 < L := Fact.out
  let J0 : HolderProfile L 1 ν →L[ℝ] CylinderHolder ν (SpatialJet Cartesian ℝ 0) :=
    (cylCompLeftCLM const0Jet0CLM).comp ((axialLiftCyl0CLM L hν₀).comp (holderProfileLowerCLM hL 0 hν₀ hν₁))
  let J1 : HolderProfile L 1 ν →L[ℝ] CylinderHolder ν (SpatialJet Cartesian ℝ 1) :=
    (cylCompLeftCLM proj2Jet1CLM).comp ((axialLiftCyl0CLM L hν₀).comp (holderProfileDerivCLM L 0 ν))
  let toAmb : HolderProfile L 1 ν →L[ℝ] ((j : Fin 2) → CylinderHolder ν (SpatialJet Cartesian ℝ j)) :=
    ContinuousLinearMap.pi fun j ↦ match j with | 0 => J0 | 1 => J1
  toAmb.codRestrict (tubeJetSubmodule L 1 ν ℝ) fun f ↦ by
    refine ⟨fun j x hx ↦ ?_, fun j x ↦ ?_⟩
    · fin_cases j
      have hFun : (toAmb f 0).toCartesian = fun y : Cartesian ↦
          if y ∈ cylinderClosure then const0Jet0CLM (liftCircle L f (y 2)) else 0 := by
        ext y v; by_cases hy : y ∈ cylinderClosure
        · rw [CylinderHolder.toCartesian_apply_mem _ hy]; simp [hy]; rfl
        · rw [CylinderHolder.toCartesian_apply_notMem _ hy]; simp [hy]
      have hLoc : (toAmb f 0).toCartesian =ᶠ[𝓝 x] fun y : Cartesian ↦ const0Jet0CLM (liftCircle L f (y 2)) := by
        filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
        rw [hFun]; simp [subset_cylinderClosure_of_mem_tube hy]
      have hF : HasDerivAt (liftCircle L f) (deriv (liftCircle L f) (x 2)) (x 2) :=
        (f.property.1.differentiable one_ne_zero (x 2)).hasDerivAt
      have hZ : HasFDerivAt (fun y : Cartesian ↦ liftCircle L f (y 2))
          (deriv (liftCircle L f) (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)) x := by
        change HasFDerivAt ((liftCircle L f.val) ∘ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) _ x
        exact hF.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt
      have hD : HasFDerivAt (fun y : Cartesian ↦ const0Jet0CLM (liftCircle L f (y 2)))
          (const0Jet0CLM.comp (deriv (liftCircle L f) (x 2) • EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3))) x :=
        const0Jet0CLM.hasFDerivAt.comp x hZ
      refine (hD.congr_of_eventuallyEq hLoc).congr_fderiv ?_
      ext v w
      simp [toAmb, J1, const0Jet0CLM, proj2Jet1CLM,
        CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
    · fin_cases j
      · change const0Jet0CLM (liftCircle L f ((shiftCylinderClosure L x).1 2)) =
            const0Jet0CLM (liftCircle L f (x.1 2))
        have hS : (shiftCylinderClosure L x).1 2 = x.1 2 + L := rfl
        rw [hS, liftCircle_periodic f (x.1 2)]
      · change proj2Jet1CLM (liftCircle L (holderProfileDerivCLM L 0 ν f) ((shiftCylinderClosure L x).1 2)) =
            proj2Jet1CLM (liftCircle L (holderProfileDerivCLM L 0 ν f) (x.1 2))
        have hS : (shiftCylinderClosure L x).1 2 = x.1 2 + L := rfl
        rw [hS, liftCircle_periodic (holderProfileDerivCLM L 0 ν f) (x.1 2)]

@[simp] theorem tubeVal_axialLiftTube1CLM {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (f : HolderProfile L 1 ν) (x : ↥cylinderClosure) :
    tubeVal (axialLiftTube1CLM L hν₀ hν₁ f) x = liftCircle L f (x.1 2) := by
  change (continuousMultilinearCurryFin0 ℝ Cartesian ℝ).symm (liftCircle L f (x.1 2)) Fin.elim0 = _
  simp

private def bilin0CLM {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) :
    A →L[ℝ] B →L[ℝ] SpatialJet Cartesian C 0 :=
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun b ↦ (continuousMultilinearCurryFin0 ℝ Cartesian C).symm (m a b)
          map_add' := fun b₁ b₂ ↦ by
            ext v; change (m a) (b₁ + b₂) = (m a) b₁ + (m a) b₂; exact map_add (m a) b₁ b₂
          map_smul' := fun r b ↦ by
            ext v; change (m a) (r • b) = r • (m a) b; exact map_smul (m a) r b }
      map_add' := fun a₁ a₂ ↦ by
        ext b v; change m (a₁ + a₂) b = m a₁ b + m a₂ b; rw [map_add, add_apply]
      map_smul' := fun r a ↦ by
        ext b v; change m (r • a) b = r • m a b; rw [map_smul, smul_apply] }
    ‖m‖
    (fun a b ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun _ ↦ ?_
      simpa using (m.le_opNorm₂ a b))

private def bilin1LCLM {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) :
    (Cartesian →L[ℝ] A) →L[ℝ] B →L[ℝ] SpatialJet Cartesian C 1 :=
  LinearMap.mkContinuous₂
    { toFun := fun da ↦
        { toFun := fun b ↦
            (continuousMultilinearCurryFin1 ℝ Cartesian C).symm ((m.flip b).comp da)
          map_add' := fun b₁ b₂ ↦ by
            ext v; change m (da (v 0)) (b₁ + b₂) = m (da (v 0)) b₁ + m (da (v 0)) b₂
            exact map_add (m (da (v 0))) b₁ b₂
          map_smul' := fun r b ↦ by
            ext v; change m (da (v 0)) (r • b) = r • m (da (v 0)) b
            exact map_smul (m (da (v 0))) r b }
      map_add' := fun da₁ da₂ ↦ by
        ext b v; change m (da₁ (v 0) + da₂ (v 0)) b = m (da₁ (v 0)) b + m (da₂ (v 0)) b
        rw [map_add, add_apply]
      map_smul' := fun r da ↦ by
        ext b v; change m (r • da (v 0)) b = r • m (da (v 0)) b
        rw [map_smul, smul_apply] }
    ‖m‖
    (fun da b ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      rw [Fin.prod_univ_one]
      change ‖m (da (v 0)) b‖ ≤ ‖m‖ * ‖da‖ * ‖b‖ * ‖v 0‖
      calc
        ‖m (da (v 0)) b‖ ≤ ‖m‖ * ‖da (v 0)‖ * ‖b‖ := m.le_opNorm₂ (da (v 0)) b
        _ ≤ ‖m‖ * (‖da‖ * ‖v 0‖) * ‖b‖ := by
            gcongr; exact da.le_opNorm (v 0)
        _ = ‖m‖ * ‖da‖ * ‖b‖ * ‖v 0‖ := by ring)

private def bilin1RCLM {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) :
    A →L[ℝ] (Cartesian →L[ℝ] B) →L[ℝ] SpatialJet Cartesian C 1 :=
  LinearMap.mkContinuous₂
    { toFun := fun a ↦
        { toFun := fun db ↦
            (continuousMultilinearCurryFin1 ℝ Cartesian C).symm ((m a).comp db)
          map_add' := fun db₁ db₂ ↦ by
            ext v; change m a (db₁ (v 0) + db₂ (v 0)) = m a (db₁ (v 0)) + m a (db₂ (v 0))
            exact map_add (m a) (db₁ (v 0)) (db₂ (v 0))
          map_smul' := fun r db ↦ by
            ext v; change m a (r • db (v 0)) = r • m a (db (v 0))
            exact map_smul (m a) r (db (v 0)) }
      map_add' := fun a₁ a₂ ↦ by
        ext db v; change m (a₁ + a₂) (db (v 0)) = m a₁ (db (v 0)) + m a₂ (db (v 0))
        rw [map_add, add_apply]
      map_smul' := fun r a ↦ by
        ext db v; change m (r • a) (db (v 0)) = r • m a (db (v 0))
        rw [map_smul, smul_apply] }
    ‖m‖
    (fun a db ↦ by
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
      rw [Fin.prod_univ_one]
      change ‖m a (db (v 0))‖ ≤ ‖m‖ * ‖a‖ * ‖db‖ * ‖v 0‖
      calc
        ‖m a (db (v 0))‖ ≤ ‖m‖ * ‖a‖ * ‖db (v 0)‖ := m.le_opNorm₂ a (db (v 0))
        _ ≤ ‖m‖ * ‖a‖ * (‖db‖ * ‖v 0‖) := by
            gcongr; exact db.le_opNorm (v 0)
        _ = ‖m‖ * ‖a‖ * ‖db‖ * ‖v 0‖ := by ring)

private theorem bilin0CLM_apply_le {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (a : A) (b : B) :
    ‖bilin0CLM m a b‖ ≤ ‖m‖ * ‖a‖ * ‖b‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [Fin.prod_univ_zero, mul_one]
  exact m.le_opNorm₂ a b

private theorem bilin1LCLM_apply_le {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (da : Cartesian →L[ℝ] A) (b : B) :
    ‖bilin1LCLM m da b‖ ≤ ‖m‖ * ‖da‖ * ‖b‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [Fin.prod_univ_one]
  change ‖m (da (v 0)) b‖ ≤ ‖m‖ * ‖da‖ * ‖b‖ * ‖v 0‖
  calc
    ‖m (da (v 0)) b‖ ≤ ‖m‖ * ‖da (v 0)‖ * ‖b‖ := m.le_opNorm₂ (da (v 0)) b
    _ ≤ ‖m‖ * (‖da‖ * ‖v 0‖) * ‖b‖ := by gcongr; exact da.le_opNorm (v 0)
    _ = ‖m‖ * ‖da‖ * ‖b‖ * ‖v 0‖ := by ring

private theorem bilin1RCLM_apply_le {A B C : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [NormedAddCommGroup C] [NormedSpace ℝ C]
    (m : A →L[ℝ] B →L[ℝ] C) (a : A) (db : Cartesian →L[ℝ] B) :
    ‖bilin1RCLM m a db‖ ≤ ‖m‖ * ‖a‖ * ‖db‖ := by
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  rw [Fin.prod_univ_one]
  change ‖m a (db (v 0))‖ ≤ ‖m‖ * ‖a‖ * ‖db‖ * ‖v 0‖
  calc
    ‖m a (db (v 0))‖ ≤ ‖m‖ * ‖a‖ * ‖db (v 0)‖ := m.le_opNorm₂ a (db (v 0))
    _ ≤ ‖m‖ * ‖a‖ * (‖db‖ * ‖v 0‖) := by gcongr; exact db.le_opNorm (v 0)
    _ = ‖m‖ * ‖a‖ * ‖db‖ * ‖v 0‖ := by ring

private theorem norm_cylBilinCLM_apply_le {σ : ℝ} {A B C : Type*}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    (n : A →L[ℝ] B →L[ℝ] C) (K : ℝ) (hK : 0 ≤ K)
    (hn : ∀ a b, ‖n a b‖ ≤ K * ‖a‖ * ‖b‖)
    (f : CylinderHolder σ A) (g : CylinderHolder σ B) :
    ‖cylBilinCLM (σ := σ) n f g‖ ≤ 3 * K * ‖f‖ * ‖g‖ := by
  let hCont : Continuous (fun x : ↥cylinderClosure ↦ n (f x) (g x)) :=
    n.continuous₂.comp (f.continuous_toFun.prodMk g.continuous_toFun)
  have hB1 : ∀ x : ↥cylinderClosure, ‖n (f x) (g x)‖ ≤ K * ‖f‖ * ‖g‖ := fun x ↦
    (hn (f x) (g x)).trans (by gcongr <;> [exact f.norm_apply_le x; exact g.norm_apply_le x])
  have hB2 : ∀ x y : ↥cylinderClosure, ‖n (f x) (g x) - n (f y) (g y)‖ ≤
      (K * ‖f‖ * ‖g‖ + K * ‖f‖ * ‖g‖) * dist x.1 y.1 ^ σ := fun x y ↦ by
    have hEq : n (f x) (g x) - n (f y) (g y) = n (f x - f y) (g x) + n (f y) (g x - g y) := by
      simp only [map_sub, sub_apply]; abel
    rw [hEq]
    calc
      ‖n (f x - f y) (g x) + n (f y) (g x - g y)‖
          ≤ ‖n (f x - f y) (g x)‖ + ‖n (f y) (g x - g y)‖ := norm_add_le _ _
      _ ≤ K * ‖f x - f y‖ * ‖g x‖ + K * ‖f y‖ * ‖g x - g y‖ :=
            add_le_add (hn _ _) (hn _ _)
      _ ≤ K * (‖f‖ * dist x.1 y.1 ^ σ) * ‖g‖ +
            K * ‖f‖ * (‖g‖ * dist x.1 y.1 ^ σ) := by
            gcongr
            · exact f.norm_sub_le_holder x y
            · exact g.norm_apply_le x
            · exact f.norm_apply_le y
            · exact g.norm_sub_le_holder x y
      _ = (K * ‖f‖ * ‖g‖ + K * ‖f‖ * ‖g‖) * dist x.1 y.1 ^ σ := by ring
  have hEq : cylBilinCLM (σ := σ) n f g =
      CylinderHolder.ofBounds hCont (K * ‖f‖ * ‖g‖) (K * ‖f‖ * ‖g‖ + K * ‖f‖ * ‖g‖)
        (by positivity) (by positivity) hB1 hB2 := by
    ext x; rfl
  rw [hEq]
  exact (CylinderHolder.norm_ofBounds_le hCont _ _ (by positivity) (by positivity) hB1 hB2).trans_eq (by ring)

private def tubeJet1BilinStep (L : ℝ) (ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 1 ν A) :
    TubeJetTuple L 1 ν B →ₗ[ℝ] ((j : Fin 2) → CylinderHolder ν (SpatialJet Cartesian C j)) where
  toFun b j := match j with
    | 0 => cylBilinCLM (σ := ν) (bilin0CLM m) (tubeValueCLM L 1 ν A a) (tubeValueCLM L 1 ν B b)
    | 1 => cylBilinCLM (σ := ν) (bilin1LCLM m) (tubeFDerivCLM L 0 ν A a) (tubeValueCLM L 1 ν B b) +
           cylBilinCLM (σ := ν) (bilin1RCLM m) (tubeValueCLM L 1 ν A a) (tubeFDerivCLM L 0 ν B b)
  map_add' b₁ b₂ := funext fun j ↦ by
    rw [Pi.add_apply]
    fin_cases j
    · dsimp only; rw [map_add, map_add]
    · dsimp only; rw [map_add, map_add, map_add, map_add]; abel
  map_smul' r b := funext fun j ↦ by
    rw [RingHom.id_apply, Pi.smul_apply]
    fin_cases j
    · dsimp only; rw [map_smul, map_smul]
    · dsimp only; rw [map_smul, map_smul, map_smul, map_smul, smul_add]

private def tubeJet1BilinBound (L : ℝ) (ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C) : ℝ :=
  let vA : TubeJetTuple L 1 ν A →L[ℝ] CylinderHolder ν A := tubeValueCLM L 1 ν A
  let dA : TubeJetTuple L 1 ν A →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] A) := tubeFDerivCLM L 0 ν A
  let vB : TubeJetTuple L 1 ν B →L[ℝ] CylinderHolder ν B := tubeValueCLM L 1 ν B
  let dB : TubeJetTuple L 1 ν B →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] B) := tubeFDerivCLM L 0 ν B
  max (3 * ‖m‖ * ‖vA‖ * ‖vB‖) (3 * ‖m‖ * ‖dA‖ * ‖vB‖ + 3 * ‖m‖ * ‖vA‖ * ‖dB‖)

private theorem tubeJet1BilinBound_nonneg (L : ℝ) (ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C) :
    0 ≤ tubeJet1BilinBound L ν m :=
  le_max_of_le_left (by positivity)

private theorem norm_tubeJet1BilinStep_le (L : ℝ) (ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    ‖tubeJet1BilinStep L ν m a b‖ ≤ tubeJet1BilinBound L ν m * ‖a‖ * ‖b‖ := by
  let vA : TubeJetTuple L 1 ν A →L[ℝ] CylinderHolder ν A := tubeValueCLM L 1 ν A
  let dA : TubeJetTuple L 1 ν A →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] A) := tubeFDerivCLM L 0 ν A
  let vB : TubeJetTuple L 1 ν B →L[ℝ] CylinderHolder ν B := tubeValueCLM L 1 ν B
  let dB : TubeJetTuple L 1 ν B →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] B) := tubeFDerivCLM L 0 ν B
  let B0 := cylBilinCLM (σ := ν) (bilin0CLM m)
  let B1L := cylBilinCLM (σ := ν) (bilin1LCLM m)
  let B1R := cylBilinCLM (σ := ν) (bilin1RCLM m)
  let C0 : ℝ := 3 * ‖m‖ * ‖vA‖ * ‖vB‖
  let C1 : ℝ := 3 * ‖m‖ * ‖dA‖ * ‖vB‖ + 3 * ‖m‖ * ‖vA‖ * ‖dB‖
  let Ctot : ℝ := tubeJet1BilinBound L ν m
  have hCtot : 0 ≤ Ctot := tubeJet1BilinBound_nonneg L ν m
  rw [Pi.norm_def]
  have hBd0 : ‖tubeJet1BilinStep L ν m a b 0‖ ≤ C0 * ‖a‖ * ‖b‖ := by
    dsimp only [tubeJet1BilinStep]
    calc
      ‖B0 (vA a) (vB b)‖ ≤ 3 * ‖m‖ * ‖vA a‖ * ‖vB b‖ :=
          norm_cylBilinCLM_apply_le (bilin0CLM m) ‖m‖ (norm_nonneg m)
            (bilin0CLM_apply_le m) (vA a) (vB b)
      _ ≤ 3 * ‖m‖ * (‖vA‖ * ‖a‖) * (‖vB‖ * ‖b‖) := by
          gcongr
          · exact vA.le_opNorm a
          · exact vB.le_opNorm b
      _ = C0 * ‖a‖ * ‖b‖ := by dsimp only [C0]; ring
  have hBd1 : ‖tubeJet1BilinStep L ν m a b 1‖ ≤ C1 * ‖a‖ * ‖b‖ := by
    dsimp only [tubeJet1BilinStep]
    have hL : ‖B1L (dA a) (vB b)‖ ≤ 3 * ‖m‖ * ‖dA‖ * ‖vB‖ * ‖a‖ * ‖b‖ := by
      calc
        ‖B1L (dA a) (vB b)‖ ≤ 3 * ‖m‖ * ‖dA a‖ * ‖vB b‖ :=
            norm_cylBilinCLM_apply_le (bilin1LCLM m) ‖m‖ (norm_nonneg m)
              (bilin1LCLM_apply_le m) (dA a) (vB b)
        _ ≤ 3 * ‖m‖ * (‖dA‖ * ‖a‖) * (‖vB‖ * ‖b‖) := by
            gcongr
            · exact dA.le_opNorm a
            · exact vB.le_opNorm b
        _ = _ := by ring
    have hR : ‖B1R (vA a) (dB b)‖ ≤ 3 * ‖m‖ * ‖vA‖ * ‖dB‖ * ‖a‖ * ‖b‖ := by
      calc
        ‖B1R (vA a) (dB b)‖ ≤ 3 * ‖m‖ * ‖vA a‖ * ‖dB b‖ :=
            norm_cylBilinCLM_apply_le (bilin1RCLM m) ‖m‖ (norm_nonneg m)
              (bilin1RCLM_apply_le m) (vA a) (dB b)
        _ ≤ 3 * ‖m‖ * (‖vA‖ * ‖a‖) * (‖dB‖ * ‖b‖) := by
            gcongr
            · exact vA.le_opNorm a
            · exact dB.le_opNorm b
        _ = _ := by ring
    exact (norm_add_le _ _).trans ((add_le_add hL hR).trans_eq (by dsimp only [C1]; ring))
  have hSup : (Finset.univ.sup fun j : Fin 2 ↦ ‖tubeJet1BilinStep L ν m a b j‖₊) ≤
      ⟨Ctot * ‖a‖ * ‖b‖, by positivity⟩ := by
    refine Finset.sup_le fun j _ ↦ ?_
    fin_cases j
    · exact Subtype.mk_le_mk.mpr (hBd0.trans (by gcongr; exact le_max_left _ _))
    · exact Subtype.mk_le_mk.mpr (hBd1.trans (by gcongr; exact le_max_right _ _))
  exact NNReal.coe_le_coe.mpr hSup

private def tubeJet1BilinAmb (L : ℝ) (ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C) :
    TubeJetTuple L 1 ν A →L[ℝ] TubeJetTuple L 1 ν B →L[ℝ]
      ((j : Fin 2) → CylinderHolder ν (SpatialJet Cartesian C j)) :=
  LinearMap.mkContinuous₂
    { toFun := tubeJet1BilinStep L ν m
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ funext fun j ↦ by
        rw [LinearMap.add_apply, Pi.add_apply]
        dsimp only [tubeJet1BilinStep, LinearMap.coe_mk, AddHom.coe_mk]
        fin_cases j
        · simp only [map_add, FunLike.coe_add, Pi.add_apply]
        · simp only [map_add, FunLike.coe_add, Pi.add_apply]; abel
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦ funext fun j ↦ by
        rw [RingHom.id_apply, LinearMap.smul_apply, Pi.smul_apply]
        dsimp only [tubeJet1BilinStep, LinearMap.coe_mk, AddHom.coe_mk]
        fin_cases j
        · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply]
        · simp only [map_smul, FunLike.coe_smul, Pi.smul_apply, smul_add] }
    (tubeJet1BilinBound L ν m)
    (fun a b ↦ norm_tubeJet1BilinStep_le L ν m a b)

private theorem norm_tubeJet1BilinAmb_le (L : ℝ) (ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    ‖tubeJet1BilinAmb L ν m a b‖ ≤ tubeJet1BilinBound L ν m * ‖a‖ * ‖b‖ :=
  norm_tubeJet1BilinStep_le L ν m a b

private theorem tubeJet1BilinAmb_mem (L : ℝ) (ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    tubeJet1BilinAmb L ν m a b ∈ tubeJetSubmodule L 1 ν C := by
  let vA : TubeJetTuple L 1 ν A →L[ℝ] CylinderHolder ν A := tubeValueCLM L 1 ν A
  let dA : TubeJetTuple L 1 ν A →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] A) := tubeFDerivCLM L 0 ν A
  let vB : TubeJetTuple L 1 ν B →L[ℝ] CylinderHolder ν B := tubeValueCLM L 1 ν B
  let dB : TubeJetTuple L 1 ν B →L[ℝ] CylinderHolder ν (Cartesian →L[ℝ] B) := tubeFDerivCLM L 0 ν B
  let B0 := cylBilinCLM (σ := ν) (bilin0CLM m)
  let B1L := cylBilinCLM (σ := ν) (bilin1LCLM m)
  let B1R := cylBilinCLM (σ := ν) (bilin1RCLM m)
  refine ⟨fun j x hx ↦ ?_, fun j x ↦ ?_⟩
  · fin_cases j
    have hxCl : x ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hx
    have hA := a.2.1 ⟨0, by decide⟩ x hx
    have hB := b.2.1 ⟨0, by decide⟩ x hx
    have hEvalA : HasFDerivAt (vA a).toCartesian (dA a ⟨x, hxCl⟩) x := by
      have hEq : (vA a).toCartesian =ᶠ[𝓝 x]
          (continuousMultilinearCurryFin0 ℝ Cartesian A) ∘ (a.1 ⟨0, by decide⟩).toCartesian := by
        filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
        have hyCl := subset_cylinderClosure_of_mem_tube hy
        simp only [Function.comp_apply, CylinderHolder.toCartesian_apply_mem _ hyCl,
          continuousMultilinearCurryFin0_apply]
        exact congrArg (a.1 ⟨0, by decide⟩ ⟨y, hyCl⟩) (Subsingleton.elim _ _)
      refine (((continuousMultilinearCurryFin0 ℝ Cartesian A).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
        x hA).congr_of_eventuallyEq hEq).congr_fderiv ?_
      ext w
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin0_apply,
        CylinderHolder.toCartesian_apply_mem _ hxCl, continuousMultilinearCurryLeftEquiv_apply,
        tubeFDerivCLM_apply]
      congr 1; ext i; fin_cases i; rfl
    have hEvalB : HasFDerivAt (vB b).toCartesian (dB b ⟨x, hxCl⟩) x := by
      have hEq : (vB b).toCartesian =ᶠ[𝓝 x]
          (continuousMultilinearCurryFin0 ℝ Cartesian B) ∘ (b.1 ⟨0, by decide⟩).toCartesian := by
        filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
        have hyCl := subset_cylinderClosure_of_mem_tube hy
        simp only [Function.comp_apply, CylinderHolder.toCartesian_apply_mem _ hyCl,
          continuousMultilinearCurryFin0_apply]
        exact congrArg (b.1 ⟨0, by decide⟩ ⟨y, hyCl⟩) (Subsingleton.elim _ _)
      refine (((continuousMultilinearCurryFin0 ℝ Cartesian B).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
        x hB).congr_of_eventuallyEq hEq).congr_fderiv ?_
      ext w
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin0_apply,
        CylinderHolder.toCartesian_apply_mem _ hxCl, continuousMultilinearCurryLeftEquiv_apply,
        tubeFDerivCLM_apply]
      congr 1; ext i; fin_cases i; rfl
    have hProd := (m.isBoundedBilinearMap.hasFDerivAt
      ((vA a).toCartesian x, (vB b).toCartesian x)).comp x (hEvalA.prodMk hEvalB)
    have hEq0 : (tubeJet1BilinAmb L ν m a b 0).toCartesian =ᶠ[𝓝 x]
        (continuousMultilinearCurryFin0 ℝ Cartesian C).symm ∘
          (fun y ↦ m ((vA a).toCartesian y) ((vB b).toCartesian y)) := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
      have hyCl := subset_cylinderClosure_of_mem_tube hy
      ext w
      simp only [Function.comp_apply, CylinderHolder.toCartesian_apply_mem _ hyCl]
      change (continuousMultilinearCurryFin0 ℝ Cartesian C).symm
          (m (vA a ⟨y, hyCl⟩) (vB b ⟨y, hyCl⟩)) w =
        (continuousMultilinearCurryFin0 ℝ Cartesian C).symm
          (m (vA a ⟨y, hyCl⟩) (vB b ⟨y, hyCl⟩)) w
      rfl
    have hComp := ((continuousMultilinearCurryFin0 ℝ Cartesian C).symm.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp
      x hProd).congr_of_eventuallyEq hEq0
    refine hComp.congr_fderiv ?_
    ext dx w
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry,
      IsBoundedBilinearMap.deriv_apply,
      ContinuousLinearMap.prod_apply,
      continuousMultilinearCurryFin0_symm_apply,
      CylinderHolder.toCartesian_apply_mem _ hxCl,
      CylinderHolder.toCartesian_apply_mem _ hxCl,
      CylinderHolder.toCartesian_apply_mem _ hxCl,
      continuousMultilinearCurryLeftEquiv_apply]
    have hW : Fin.cons dx w = ![dx] := by ext i; fin_cases i; rfl
    change m (vA a ⟨x, hxCl⟩) (dB b ⟨x, hxCl⟩ dx) +
        m (dA a ⟨x, hxCl⟩ dx) (vB b ⟨x, hxCl⟩) =
      ((B1L (dA a) (vB b) + B1R (vA a) (dB b)) ⟨x, hxCl⟩) (Fin.cons dx w)
    rw [hW]
    change m (vA a ⟨x, hxCl⟩) (dB b ⟨x, hxCl⟩ dx) +
        m (dA a ⟨x, hxCl⟩ dx) (vB b ⟨x, hxCl⟩) =
      B1L (dA a) (vB b) ⟨x, hxCl⟩ ![dx] + B1R (vA a) (dB b) ⟨x, hxCl⟩ ![dx]
    rw [cylBilinCLM_apply, cylBilinCLM_apply]
    exact add_comm _ _
  · have hPerA0 : vA a (shiftCylinderClosure L x) = vA a x := by
      rw [tubeValueCLM_apply, tubeValueCLM_apply]
      dsimp only [tubeVal]
      rw [a.2.2 ⟨0, by decide⟩ x]
    have hPerB0 : vB b (shiftCylinderClosure L x) = vB b x := by
      rw [tubeValueCLM_apply, tubeValueCLM_apply]
      dsimp only [tubeVal]
      rw [b.2.2 ⟨0, by decide⟩ x]
    have hPerA1 : dA a (shiftCylinderClosure L x) = dA a x := by
      ext v; rw [tubeFDerivCLM_apply, tubeFDerivCLM_apply, a.2.2 ⟨1, by decide⟩ x]
    have hPerB1 : dB b (shiftCylinderClosure L x) = dB b x := by
      ext v; rw [tubeFDerivCLM_apply, tubeFDerivCLM_apply, b.2.2 ⟨1, by decide⟩ x]
    fin_cases j
    · change B0 (vA a) (vB b) (shiftCylinderClosure L x) = B0 (vA a) (vB b) x
      change bilin0CLM m (vA a (shiftCylinderClosure L x)) (vB b (shiftCylinderClosure L x)) =
        bilin0CLM m (vA a x) (vB b x)
      rw [hPerA0, hPerB0]
    · change (B1L (dA a) (vB b) + B1R (vA a) (dB b)) (shiftCylinderClosure L x) =
        (B1L (dA a) (vB b) + B1R (vA a) (dB b)) x
      change bilin1LCLM m (dA a (shiftCylinderClosure L x)) (vB b (shiftCylinderClosure L x)) +
          bilin1RCLM m (vA a (shiftCylinderClosure L x)) (dB b (shiftCylinderClosure L x)) =
        bilin1LCLM m (dA a x) (vB b x) + bilin1RCLM m (vA a x) (dB b x)
      rw [hPerA0, hPerB0, hPerA1, hPerB1]

/-- Continuous bilinear multiplication on `TubeJetTuple L 1 ν`. -/
def tubeJet1BilinCLM (L : ℝ) (ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C) :
    TubeJetTuple L 1 ν A →L[ℝ] TubeJetTuple L 1 ν B →L[ℝ] TubeJetTuple L 1 ν C :=
  let toAmb := tubeJet1BilinAmb L ν m
  let step (a : TubeJetTuple L 1 ν A) : TubeJetTuple L 1 ν B →ₗ[ℝ] TubeJetTuple L 1 ν C :=
    { toFun := fun b ↦ ⟨toAmb a b, tubeJet1BilinAmb_mem L ν m a b⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext ((toAmb a).map_add b₁ b₂)
      map_smul' := fun r b ↦ Subtype.ext ((toAmb a).map_smul r b) }
  let F : TubeJetTuple L 1 ν A →ₗ[ℝ] TubeJetTuple L 1 ν B →ₗ[ℝ] TubeJetTuple L 1 ν C :=
    { toFun := step
      map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦
        Subtype.ext (congrArg (fun f : TubeJetTuple L 1 ν B →L[ℝ]
          ((j : Fin 2) → CylinderHolder ν (SpatialJet Cartesian C j)) ↦ f b) (toAmb.map_add a₁ a₂))
      map_smul' := fun r a ↦ LinearMap.ext fun b ↦
        Subtype.ext (congrArg (fun f : TubeJetTuple L 1 ν B →L[ℝ]
          ((j : Fin 2) → CylinderHolder ν (SpatialJet Cartesian C j)) ↦ f b) (toAmb.map_smul r a)) }
  LinearMap.mkContinuous₂ F (tubeJet1BilinBound L ν m) fun a b ↦ by
    have hEq : ‖F a b‖ = ‖toAmb a b‖ := rfl
    rw [hEq]
    exact norm_tubeJet1BilinAmb_le L ν m a b

@[simp] theorem tubeVal_tubeJet1BilinCLM {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) (x : ↥cylinderClosure) :
    tubeVal (tubeJet1BilinCLM L ν m a b) x = m (tubeVal a x) (tubeVal b x) := by
  have h1 : tubeVal (tubeJet1BilinCLM L ν m a b) x =
      cylBilinCLM (σ := ν) (bilin0CLM m) (tubeValueCLM L 1 ν A a) (tubeValueCLM L 1 ν B b) x Fin.elim0 := rfl
  rw [h1, cylBilinCLM_apply]
  dsimp only [bilin0CLM]
  simp [tubeValueCLM_apply]

private theorem tubeJet1BilinCLM_add_left {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a₁ a₂ : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    tubeJet1BilinCLM L ν m (a₁ + a₂) b =
      tubeJet1BilinCLM L ν m a₁ b + tubeJet1BilinCLM L ν m a₂ b := by
  have h := ContinuousLinearMap.map_add (tubeJet1BilinCLM L ν m) a₁ a₂
  exact ContinuousLinearMap.ext_iff.mp h b

private theorem tubeJet1BilinCLM_smul_left {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (r : ℝ) (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    tubeJet1BilinCLM L ν m (r • a) b = r • tubeJet1BilinCLM L ν m a b := by
  have h := ContinuousLinearMap.map_smul (tubeJet1BilinCLM L ν m) r a
  exact ContinuousLinearMap.ext_iff.mp h b

private theorem tubeJet1BilinCLM_add_right {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 1 ν A) (b₁ b₂ : TubeJetTuple L 1 ν B) :
    tubeJet1BilinCLM L ν m a (b₁ + b₂) =
      tubeJet1BilinCLM L ν m a b₁ + tubeJet1BilinCLM L ν m a b₂ :=
  ContinuousLinearMap.map_add (tubeJet1BilinCLM L ν m a) b₁ b₂

private theorem tubeJet1BilinCLM_smul_right {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (r : ℝ) (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    tubeJet1BilinCLM L ν m a (r • b) = r • tubeJet1BilinCLM L ν m a b :=
  ContinuousLinearMap.map_smul (tubeJet1BilinCLM L ν m a) r b

/-! ### 2b. Analytic basepoint inversion, normal factor, and capillary wall profile -/

/-- Lift a fixed positive smooth periodic function into `HolderProfile L k α`. -/
def holderProfileOfPositive {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {f : AddCircle L → ℝ} (hf : ContDiff ℝ (k + 1 : ℕ) (liftCircle L f)) :
    HolderProfile L k α :=
  ⟨f, hf.of_le (by exact_mod_cast Nat.le_succ k), by
    have hL : (0 : ℝ) < L := Fact.out
    have hPer (j : ℕ) : Function.Periodic (circleJet L j f) L := circleJet_periodic L j f
    have hBd : ∃ M : ℝ, 0 ≤ M ∧ ∀ j ≤ k + 1, ∀ x : ℝ, |circleJet L j f x| ≤ M := by
      have hJ (j : Fin (k + 2)) : ∃ Mj : ℝ, 0 ≤ Mj ∧ ∀ x : ℝ, |circleJet L j.val f x| ≤ Mj := by
        have hCont : Continuous (circleJet L j.val f) :=
          hf.continuous_iteratedDeriv j.val (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
        obtain ⟨M, hM⟩ := ((hPer j.val).isBounded_of_continuous hL.ne' hCont).exists_norm_le
        exact ⟨max M 0, le_max_right _ _, fun x ↦ (hM _ (mem_range_self x)).trans (le_max_left _ _)⟩
      choose M hM0 hM using hJ
      let S := ∑ j : Fin (k + 2), M j
      refine ⟨S, Finset.sum_nonneg (fun j _ ↦ hM0 j), fun j hj x ↦ ?_⟩
      exact (hM ⟨j, Nat.lt_succ_iff.mpr hj⟩ x).trans
        (Finset.single_le_sum (fun i _ ↦ hM0 i) (Finset.mem_univ _))
    obtain ⟨M, hM0, hM⟩ := hBd
    have hEd := holderEDist_le_of_jet_bounds (k := k) (α := α) hα₀ hα₁ hf
      (contDiff_const (c := (0 : ℝ))) hM0 (fun j hj x ↦ by
        rw [circleJet_zero_fun, sub_zero]; exact hM j hj x)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hEd⟩

/-- Lift a periodic `C^{k+1}` function `ℝ → ℝ` into `HolderProfile L k α`. -/
def holderProfileOfPeriodic {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {f : ℝ → ℝ} (hfPer : Function.Periodic f L) (hf : ContDiff ℝ (k + 1 : ℕ) f) :
    HolderProfile L k α :=
  holderProfileOfPositive hα₀ hα₁ (f := profileOfPeriodic f hfPer) (by
    rw [liftCircle_profileOfPeriodic]; exact hf)

@[simp] theorem liftCircle_holderProfileOfPeriodic {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {f : ℝ → ℝ} (hfPer : Function.Periodic f L) (hf : ContDiff ℝ (k + 1 : ℕ) f) (z : ℝ) :
    liftCircle L (holderProfileOfPeriodic hα₀ hα₁ hfPer hf) z = f z :=
  congrFun (liftCircle_profileOfPeriodic f hfPer) z

private theorem contDiff_inv_of_pos {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ k f) (hp : ∀ z, 0 < f z) : ContDiff ℝ k (fun z ↦ (f z)⁻¹) :=
  hf.inv fun z ↦ (hp z).ne'

/-- Constant `1` profile in `HolderProfile L k α`. -/
def constHolderProfile (L : ℝ) [Fact (0 < L)] (k : ℕ) {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (c : ℝ) : HolderProfile L k α :=
  holderProfileOfPositive hα₀ hα₁ (f := fun _ ↦ c) contDiff_const

@[simp] theorem constHolderProfile_apply {L : ℝ} [Fact (0 < L)] {k : ℕ} {α : ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (c : ℝ) (z : AddCircle L) :
    constHolderProfile L k hα₀ hα₁ c z = c := rfl

/-- Analytic inversion around a positive basepoint `h₀ : LittleHolder L 3 ν`, valued in
`HolderProfile L 2 ν`. -/
def invProfileAt {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) (h : LittleHolder L 3 ν) :
    HolderProfile L 2 ν :=
  let hL : 0 < L := Fact.out
  let inv0 : HolderProfile L 2 ν :=
    holderProfileOfPositive hν₀.le hν₁.le (f := fun z ↦ (h₀ z)⁻¹)
      (contDiff_inv_of_pos h₀.val.property.1 (fun z ↦ hh₀ (z : AddCircle L)))
  let hTo2 : LittleHolder L 3 ν →L[ℝ] HolderProfile L 2 ν :=
    (holderProfileLowerCLM hL 2 hν₀.le hν₁.le).comp (littleToHolderCLM L 3 ν)
  holderProfileMul hν₀.le hν₁.le inv0
    (oneAddRpowHolder hν₀.le hν₁.le (-1 : ℝ)
      (holderProfileMul hν₀.le hν₁.le inv0 (hTo2 h - hTo2 h₀)))

theorem analyticAt_invProfileAt {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    AnalyticAt ℝ (invProfileAt hν₀ hν₁ h₀ hh₀) h₀ := by
  let hL : 0 < L := Fact.out
  let inv0 : HolderProfile L 2 ν :=
    holderProfileOfPositive hν₀.le hν₁.le (f := fun z ↦ (h₀ z)⁻¹)
      (contDiff_inv_of_pos h₀.val.property.1 (fun z ↦ hh₀ (z : AddCircle L)))
  let hTo2 : LittleHolder L 3 ν →L[ℝ] HolderProfile L 2 ν :=
    (holderProfileLowerCLM hL 2 hν₀.le hν₁.le).comp (littleToHolderCLM L 3 ν)
  let mul0 : HolderProfile L 2 ν →L[ℝ] HolderProfile L 2 ν :=
    holderProfileMul hν₀.le hν₁.le inv0
  let δ : LittleHolder L 3 ν → HolderProfile L 2 ν := fun h ↦ mul0 (hTo2 h - hTo2 h₀)
  have hδ : AnalyticAt ℝ δ h₀ :=
    (mul0.analyticAt _).comp ((hTo2.analyticAt h₀).sub analyticAt_const)
  have hδ0 : δ h₀ = 0 := by simp [δ]
  have hPow : AnalyticAt ℝ (oneAddRpowHolder (L := L) (k := 2) hν₀.le hν₁.le (-1 : ℝ)) (δ h₀) := by
    rw [hδ0]
    exact oneAddRpowHolder_analyticOnNhd hν₀.le hν₁.le (-1) 0
      (Metric.mem_ball_self (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
        (one_le_holderMulScale L 2 hν₀.le hν₁.le))))
  exact (mul0.analyticAt _).comp (hPow.comp hδ)

theorem invProfileAt_eventuallyEq {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ∀ᶠ h in 𝓝 h₀, (∀ z, 0 < h z) ∧ ∀ z, invProfileAt hν₀ hν₁ h₀ hh₀ h z = (h z)⁻¹ := by
  let hL : 0 < L := Fact.out
  let inv0 : HolderProfile L 2 ν :=
    holderProfileOfPositive hν₀.le hν₁.le (f := fun z ↦ (h₀ z)⁻¹)
      (contDiff_inv_of_pos h₀.val.property.1 (fun z ↦ hh₀ (z : AddCircle L)))
  let hTo2 : LittleHolder L 3 ν →L[ℝ] HolderProfile L 2 ν :=
    (holderProfileLowerCLM hL 2 hν₀.le hν₁.le).comp (littleToHolderCLM L 3 ν)
  let δ : LittleHolder L 3 ν → HolderProfile L 2 ν :=
    fun h ↦ holderProfileMul hν₀.le hν₁.le inv0 (hTo2 h - hTo2 h₀)
  have hδCont : ContinuousAt δ h₀ :=
    ((holderProfileMul hν₀.le hν₁.le inv0).continuous.comp (hTo2.continuous.sub continuous_const)).continuousAt
  let R := min ((holderMulScale L 2 hν₀.le hν₁.le)⁻¹) (1 / 2 : ℝ)
  have hR : 0 < R := lt_min
    (inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_holderMulScale L 2 hν₀.le hν₁.le)))
    (by positivity)
  have hBall : ∀ᶠ h in 𝓝 h₀, ‖δ h‖ < R := by
    have h0 : δ h₀ = 0 := by simp [δ]
    have hEv := hδCont.tendsto (Metric.isOpen_ball.mem_nhds (by
      rw [Metric.mem_ball, dist_zero_right, h0, norm_zero]; exact hR))
    filter_upwards [hEv] with h hh
    simpa [Metric.mem_ball, dist_zero_right] using hh
  filter_upwards [hBall] with h hh
  have hSmall : ‖δ h‖ < (holderMulScale L 2 hν₀.le hν₁.le)⁻¹ := lt_of_lt_of_le hh (min_le_left _ _)
  have hHalf : ‖δ h‖ < 1 / 2 := lt_of_lt_of_le hh (min_le_right _ _)
  have hStep (z : AddCircle L) : 0 < 1 + δ h z := by
    have hAbs : |δ h z| ≤ ‖δ h‖ := by
      refine Quotient.inductionOn z fun x ↦ ?_
      simpa only [circleJet, iteratedDeriv_zero, liftCircle] using
        abs_circleJet_le_norm (δ h) (Nat.zero_le 2) x
    linarith [abs_le.mp hAbs]
  have hPos : ∀ z, 0 < h z := fun z ↦ by
    have hId : (h₀ z)⁻¹ * (h z - h₀ z) = δ h z := rfl
    have hEq : h z = h₀ z * (1 + δ h z) := by
      rw [← hId]; field_simp [(hh₀ z).ne']; ring
    rw [hEq]
    exact mul_pos (hh₀ z) (hStep z)
  refine ⟨hPos, fun z ↦ ?_⟩
  change inv0 z * oneAddRpowHolder hν₀.le hν₁.le (-1 : ℝ) (δ h) z = (h z)⁻¹
  rw [oneAddRpowHolder_apply hν₀.le hν₁.le (-1 : ℝ) hSmall z, Real.rpow_neg_one]
  have hId : δ h z = (h₀ z)⁻¹ * (h z - h₀ z) := rfl
  rw [hId]
  change (h₀ z)⁻¹ * (1 + (h₀ z)⁻¹ * (h z - h₀ z))⁻¹ = (h z)⁻¹
  field_simp [(hh₀ z).ne', (hPos z).ne']; ring

private theorem contDiff_deriv_of_contDiff_succ {k : ℕ} {f : ℝ → ℝ}
    (hf : ContDiff ℝ (k + 1 : ℕ) f) : ContDiff ℝ k (deriv f) := by
  have hf' : ContDiff ℝ (↑k + 1 : ℕ∞ω) f := by simpa only [Nat.cast_add, Nat.cast_one] using hf
  exact (contDiff_succ_iff_deriv.mp hf').2.2

private def normBaseFun {L : ℝ} {ν : ℝ} (h₀ : LittleHolder L 3 ν) (z : ℝ) : ℝ :=
  1 + (deriv (liftCircle L h₀) z) ^ 2

private theorem normBaseFun_pos {L : ℝ} {ν : ℝ} (h₀ : LittleHolder L 3 ν) (z : ℝ) :
    0 < normBaseFun h₀ z := by
  dsimp only [normBaseFun]; positivity

private theorem normBaseFun_periodic {L : ℝ} {ν : ℝ} (h₀ : LittleHolder L 3 ν) :
    Function.Periodic (normBaseFun h₀) L := fun z ↦ by
  dsimp only [normBaseFun]
  have hSh : (fun w ↦ liftCircle L h₀ (w + L)) = liftCircle L h₀ := funext (liftCircle_periodic _)
  have hD := deriv_comp_add_const (liftCircle L h₀) L z
  rw [hSh] at hD; simp [hD]

private theorem contDiff_normBaseFun {L : ℝ} {ν : ℝ} (h₀ : LittleHolder L 3 ν) :
    ContDiff ℝ (1 + 1 : ℕ) (normBaseFun h₀) :=
  contDiff_const.add (((contDiff_deriv_of_contDiff_succ h₀.val.property.1).of_le (by norm_num)).pow 2)

private def invBaseSqProfile {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) : HolderProfile L 1 ν :=
  holderProfileOfPeriodic hν₀.le hν₁.le (f := fun z ↦ (normBaseFun h₀ z)⁻¹)
    (fun z ↦ by dsimp only; rw [normBaseFun_periodic h₀ z])
    ((contDiff_normBaseFun h₀).inv fun z ↦ (normBaseFun_pos h₀ z).ne')

private def basePowProfile {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (a : ℝ) : HolderProfile L 1 ν :=
  holderProfileOfPeriodic hν₀.le hν₁.le (f := fun z ↦ (normBaseFun h₀ z) ^ a)
    (fun z ↦ by dsimp only; rw [normBaseFun_periodic h₀ z])
    ((contDiff_normBaseFun h₀).rpow contDiff_const fun z ↦ (normBaseFun_pos h₀ z).ne')

/-- Analytic power `(1 + (h')^2)^a` around `h₀ : LittleHolder L 3 ν`, valued in
`HolderProfile L 1 ν`. -/
def normFactorPowAt {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (a : ℝ) (h : LittleHolder L 3 ν) : HolderProfile L 1 ν :=
  let hL : 0 < L := Fact.out
  let d : LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileLowerCLM hL 1 hν₀.le hν₁.le).comp
      ((holderProfileDerivCLM L 2 ν).comp (littleToHolderCLM L 3 ν))
  let d₀ : HolderProfile L 1 ν := d h₀
  let δ := holderProfileMul hν₀.le hν₁.le (invBaseSqProfile hν₀ hν₁ h₀)
    (holderProfileMul hν₀.le hν₁.le (d h - d₀) (d h + d₀))
  holderProfileMul hν₀.le hν₁.le (basePowProfile hν₀ hν₁ h₀ a)
    (oneAddRpowHolder hν₀.le hν₁.le a δ)

theorem analyticAt_normFactorPowAt {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (a : ℝ) :
    AnalyticAt ℝ (normFactorPowAt hν₀ hν₁ h₀ a) h₀ := by
  let hL : 0 < L := Fact.out
  let d : LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileLowerCLM hL 1 hν₀.le hν₁.le).comp
      ((holderProfileDerivCLM L 2 ν).comp (littleToHolderCLM L 3 ν))
  let d₀ : HolderProfile L 1 ν := d h₀
  let mul := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let δ : LittleHolder L 3 ν → HolderProfile L 1 ν :=
    fun h ↦ mul (invBaseSqProfile hν₀ hν₁ h₀) (mul (d h - d₀) (d h + d₀))
  have hDiff_sq : AnalyticAt ℝ (fun h ↦ mul (d h - d₀) (d h + d₀)) h₀ :=
    (mul.analyticAt_bilinear _).comp
      (((d.analyticAt h₀).sub analyticAt_const).prod ((d.analyticAt h₀).add analyticAt_const))
  have hδ : AnalyticAt ℝ δ h₀ := ((mul (invBaseSqProfile hν₀ hν₁ h₀)).analyticAt _).comp hDiff_sq
  have hδ0 : δ h₀ = 0 := by simp [δ, d₀]
  have hPow : AnalyticAt ℝ (oneAddRpowHolder (L := L) (k := 1) hν₀.le hν₁.le a) (δ h₀) := by
    rw [hδ0]
    exact oneAddRpowHolder_analyticOnNhd hν₀.le hν₁.le a 0
      (Metric.mem_ball_self (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
        (one_le_holderMulScale L 1 hν₀.le hν₁.le))))
  exact ((mul (basePowProfile hν₀ hν₁ h₀ a)).analyticAt _).comp (hPow.comp hδ)

theorem normFactorPowAt_eventuallyEq {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (a : ℝ) :
    ∀ᶠ h in 𝓝 h₀, ∀ z : ℝ,
      liftCircle L (normFactorPowAt hν₀ hν₁ h₀ a h) z =
        (normalFactor (liftCircle L h) z) ^ (2 * a) := by
  let hL : 0 < L := Fact.out
  let d : LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileLowerCLM hL 1 hν₀.le hν₁.le).comp
      ((holderProfileDerivCLM L 2 ν).comp (littleToHolderCLM L 3 ν))
  let d₀ : HolderProfile L 1 ν := d h₀
  let mul := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let δ : LittleHolder L 3 ν → HolderProfile L 1 ν :=
    fun h ↦ mul (invBaseSqProfile hν₀ hν₁ h₀) (mul (d h - d₀) (d h + d₀))
  have hδCont : ContinuousAt δ h₀ :=
    ((mul (invBaseSqProfile hν₀ hν₁ h₀)).continuous.comp
      (mul.continuous₂.comp ((d.continuous.sub continuous_const).prodMk
        (d.continuous.add continuous_const)))).continuousAt
  have hδ0 : δ h₀ = 0 := by simp [δ, d₀]
  have hBall : ∀ᶠ h in 𝓝 h₀, ‖δ h‖ < (holderMulScale L 1 hν₀.le hν₁.le)⁻¹ := by
    have hR : 0 < (holderMulScale L 1 hν₀.le hν₁.le)⁻¹ :=
      inv_pos.mpr (lt_of_lt_of_le zero_lt_one (one_le_holderMulScale L 1 hν₀.le hν₁.le))
    have hMem : δ h₀ ∈ Metric.ball (0 : HolderProfile L 1 ν) (holderMulScale L 1 hν₀.le hν₁.le)⁻¹ := by
      rw [Metric.mem_ball, dist_zero_right, hδ0, norm_zero]; exact hR
    have hEv := hδCont.tendsto (Metric.isOpen_ball.mem_nhds hMem)
    filter_upwards [hEv] with h hh
    simpa [Metric.mem_ball, dist_zero_right] using hh
  filter_upwards [hBall] with h hh z
  have hLiftD (g : LittleHolder L 3 ν) : liftCircle L (d g) z = deriv (liftCircle L g) z :=
    congrFun (liftCircle_holderProfileDerivCLM _) z
  have hLiftInv : liftCircle L (invBaseSqProfile hν₀ hν₁ h₀) z = (normBaseFun h₀ z)⁻¹ :=
    liftCircle_holderProfileOfPeriodic _ _ _ _ z
  have hLiftBasePow : liftCircle L (basePowProfile hν₀ hν₁ h₀ a) z = (normBaseFun h₀ z) ^ a :=
    liftCircle_holderProfileOfPeriodic _ _ _ _ z
  have hDelta : liftCircle L (δ h) z = (normBaseFun h₀ z)⁻¹ *
      ((deriv (liftCircle L h) z - deriv (liftCircle L h₀) z) *
        (deriv (liftCircle L h) z + deriv (liftCircle L h₀) z)) := by
    change liftCircle L (invBaseSqProfile hν₀ hν₁ h₀) z *
        ((liftCircle L (d h) z - liftCircle L d₀ z) *
          (liftCircle L (d h) z + liftCircle L d₀ z)) = _
    rw [hLiftInv, hLiftD h, hLiftD h₀]
  have hBaseEq : 1 + (deriv (liftCircle L h) z) ^ 2 =
      normBaseFun h₀ z * (1 + liftCircle L (δ h) z) := by
    rw [hDelta]
    have hP := (normBaseFun_pos h₀ z).ne'
    dsimp only [normBaseFun] at hP ⊢
    field_simp [hP]
    ring
  have h1δ : 0 ≤ 1 + liftCircle L (δ h) z := by
    have hPos1 : 0 < 1 + (deriv (liftCircle L h) z) ^ 2 := by positivity
    rw [hBaseEq] at hPos1
    exact (mul_pos_iff.mp hPos1).elim (fun h ↦ h.2.le)
      (fun h ↦ absurd h.1 (not_lt.mpr (normBaseFun_pos h₀ z).le))
  change liftCircle L (basePowProfile hν₀ hν₁ h₀ a) z *
    oneAddRpowHolder hν₀.le hν₁.le a (δ h) (z : AddCircle L) = _
  rw [hLiftBasePow, oneAddRpowHolder_apply hν₀.le hν₁.le a hh (z : AddCircle L)]
  have hPowMul : (normBaseFun h₀ z) ^ a * (1 + liftCircle L (δ h) z) ^ a =
      (1 + (deriv (liftCircle L h) z) ^ 2) ^ a := by
    rw [← Real.mul_rpow (normBaseFun_pos h₀ z).le h1δ, ← hBaseEq]
  dsimp only [liftCircle] at hPowMul
  rw [hPowMul, normalFactor, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
    show (1 / 2 : ℝ) * (2 * a) = a by ring]

/-- Analytic capillary curvature profile `κ_h` in `HolderProfile L 1 ν` near `h₀`. -/
def curvatureProfileAt {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) (h : LittleHolder L 3 ν) :
    HolderProfile L 1 ν :=
  let hL : 0 < L := Fact.out
  let invH1 : HolderProfile L 1 ν := holderProfileLowerCLM hL 1 hν₀.le hν₁.le (invProfileAt hν₀ hν₁ h₀ hh₀ h)
  let nInv1 := normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h
  let nInv3 := normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h
  let h'' : HolderProfile L 1 ν :=
    holderProfileDerivCLM L 1 ν (holderProfileDerivCLM L 2 ν (littleToHolderCLM L 3 ν h))
  holderProfileMul hν₀.le hν₁.le invH1 nInv1 - holderProfileMul hν₀.le hν₁.le h'' nInv3

theorem analyticAt_curvatureProfileAt {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    AnalyticAt ℝ (curvatureProfileAt hν₀ hν₁ h₀ hh₀) h₀ := by
  let hL : 0 < L := Fact.out
  let mul := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let invH1 : LittleHolder L 3 ν → HolderProfile L 1 ν :=
    fun h ↦ holderProfileLowerCLM hL 1 hν₀.le hν₁.le (invProfileAt hν₀ hν₁ h₀ hh₀ h)
  let h'' : LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileDerivCLM L 1 ν).comp ((holderProfileDerivCLM L 2 ν).comp (littleToHolderCLM L 3 ν))
  have hInv : AnalyticAt ℝ invH1 h₀ :=
    ((holderProfileLowerCLM hL 1 hν₀.le hν₁.le).analyticAt _).comp
      (analyticAt_invProfileAt hν₀ hν₁ h₀ hh₀)
  have hT1 : AnalyticAt ℝ (fun h ↦ mul (invH1 h) (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h)) h₀ :=
    (mul.analyticAt_bilinear _).comp
      (hInv.prod (analyticAt_normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ)))
  have hT2 : AnalyticAt ℝ (fun h ↦ mul (h'' h) (normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h)) h₀ :=
    (mul.analyticAt_bilinear _).comp
      ((h''.analyticAt h₀).prod (analyticAt_normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ)))
  exact hT1.sub hT2

theorem curvatureProfileAt_eventuallyEq {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ∀ᶠ h in 𝓝 h₀, ∀ z : ℝ,
      liftCircle L (curvatureProfileAt hν₀ hν₁ h₀ hh₀ h) z = curvature h z := by
  filter_upwards [invProfileAt_eventuallyEq hν₀ hν₁ h₀ hh₀,
    normFactorPowAt_eventuallyEq hν₀ hν₁ h₀ (-1 / 2 : ℝ),
    normFactorPowAt_eventuallyEq hν₀ hν₁ h₀ (-3 / 2 : ℝ)] with h hhInv hN1 hN3 z
  have hN1' : liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h) z =
      (normalFactor (liftCircle L h) z)⁻¹ := by
    rw [hN1 z, show 2 * (-1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hN3' : liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h) z =
      (normalFactor (liftCircle L h) z ^ 3)⁻¹ := by
    rw [hN3 z, show 2 * (-3 / 2 : ℝ) = -(3 : ℕ) by norm_num, Real.rpow_neg (normalFactor_pos _ _).le,
      Real.rpow_natCast]
  have hSub : liftCircle L (curvatureProfileAt hν₀ hν₁ h₀ hh₀ h) z =
      invProfileAt hν₀ hν₁ h₀ hh₀ h (z : AddCircle L) *
        liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h) z -
      deriv (deriv (liftCircle L h)) z *
        liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h) z := by
    change (invProfileAt hν₀ hν₁ h₀ hh₀ h (z : AddCircle L)) *
        liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h) z -
      liftCircle L (holderProfileDerivCLM L 1 ν (holderProfileDerivCLM L 2 ν h.val)) z *
        liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-3 / 2 : ℝ) h) z = _
    simp only [liftCircle_holderProfileDerivCLM]
  rw [hSub, hhInv.2, hN1', hN3']
  unfold curvature normalFactor
  dsimp only [liftCircle]
  ring

/-- Analytic capillary wall profile `(-γ κ_h / N, γ κ_h h' / N) : WallProfile L ν` near `h₀`. -/
def capillaryWallProfileAt {L : ℝ} [Fact (0 < L)] (γ : ℝ) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) (h : LittleHolder L 3 ν) :
    WallProfile L ν :=
  let hL : 0 < L := Fact.out
  let κ := curvatureProfileAt hν₀ hν₁ h₀ hh₀ h
  let nInv := normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h
  let h' : HolderProfile L 1 ν :=
    holderProfileLowerCLM hL 1 hν₀.le hν₁.le (holderProfileDerivCLM L 2 ν (littleToHolderCLM L 3 ν h))
  let w₁ := (-γ) • holderProfileMul hν₀.le hν₁.le κ nInv
  let w₂ := γ • holderProfileMul hν₀.le hν₁.le (holderProfileMul hν₀.le hν₁.le κ h') nInv
  (w₁, w₂)

theorem analyticAt_capillaryWallProfileAt {L : ℝ} [Fact (0 < L)] (γ : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    AnalyticAt ℝ (capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀) h₀ := by
  let hL : 0 < L := Fact.out
  let mul := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let h' : LittleHolder L 3 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileLowerCLM hL 1 hν₀.le hν₁.le).comp
      ((holderProfileDerivCLM L 2 ν).comp (littleToHolderCLM L 3 ν))
  have hκ := analyticAt_curvatureProfileAt hν₀ hν₁ h₀ hh₀
  have hN := analyticAt_normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ)
  have hw₁ : AnalyticAt ℝ (fun h ↦ (-γ) • mul (curvatureProfileAt hν₀ hν₁ h₀ hh₀ h)
      (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h)) h₀ :=
    ((-γ : ℝ) • ContinuousLinearMap.id ℝ (HolderProfile L 1 ν)).analyticAt _ |>.comp
      ((mul.analyticAt_bilinear _).comp (hκ.prod hN))
  have hκh' : AnalyticAt ℝ (fun h ↦ mul (curvatureProfileAt hν₀ hν₁ h₀ hh₀ h) (h' h)) h₀ :=
    (mul.analyticAt_bilinear _).comp (hκ.prod (h'.analyticAt h₀))
  have hw₂ : AnalyticAt ℝ (fun h ↦ γ • mul (mul (curvatureProfileAt hν₀ hν₁ h₀ hh₀ h) (h' h))
      (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h)) h₀ :=
    ((γ : ℝ) • ContinuousLinearMap.id ℝ (HolderProfile L 1 ν)).analyticAt _ |>.comp
      ((mul.analyticAt_bilinear _).comp (hκh'.prod hN))
  exact hw₁.prod hw₂

theorem capillaryWallProfileAt_eventuallyEqOn {L : ℝ} [Fact (0 < L)] (γ : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ∀ᶠ h in 𝓝 h₀, (∀ z, 0 < h z) ∧
      EqOn (wallFieldOfProfile L (capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h))
        (capillaryWall γ h) (surface h) := by
  filter_upwards [invProfileAt_eventuallyEq hν₀ hν₁ h₀ hh₀,
    curvatureProfileAt_eventuallyEq hν₀ hν₁ h₀ hh₀,
    normFactorPowAt_eventuallyEq hν₀ hν₁ h₀ (-1 / 2 : ℝ)] with h hhPos hKap hN1
  refine ⟨hhPos.1, fun q hq ↦ ?_⟩
  have hN1' (z : ℝ) : liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h) z =
      (normalFactor (liftCircle L h) z)⁻¹ := by
    rw [hN1 z, show 2 * (-1 / 2 : ℝ) = -1 by ring, Real.rpow_neg_one]
  have hc : Continuous (fun z ↦ h z) :=
    continuous_coinduced_dom.mpr h.val.property.1.continuous
  rcases q with ⟨q1, q2⟩
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q2
  have hNorm : ‖q1‖ = liftCircle L h z := by
    rw [surface_eq_radiusGraph hc hhPos.1] at hq
    exact hq
  have hh_pos : 0 < liftCircle L h z := hhPos.1 (z : AddCircle L)
  have hEqW : wallFieldOfProfile L (capillaryWallProfileAt γ hν₀ hν₁ h₀ hh₀ h) (q1, (z : AddCircle L)) =
      (-γ * curvature h z) • outwardNormal h q1 z := by
    have hq_norm_ne : ‖q1‖ ≠ 0 := by rw [hNorm]; exact hh_pos.ne'
    simp only [wallFieldOfProfile, hq_norm_ne, ↓reduceIte, capillaryWallProfileAt]
    ext i; fin_cases i
    · change (-γ * (liftCircle L (curvatureProfileAt hν₀ hν₁ h₀ hh₀ h) z *
          liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h) z)) * (q1 0 / ‖q1‖) =
        (-γ * curvature h z) * ((q1 0 / liftCircle L h z) / normalFactor (liftCircle L h) z)
      rw [hKap z, hN1' z, hNorm]; ring
    · change (-γ * (liftCircle L (curvatureProfileAt hν₀ hν₁ h₀ hh₀ h) z *
          liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h) z)) * (q1 1 / ‖q1‖) =
        (-γ * curvature h z) * ((q1 1 / liftCircle L h z) / normalFactor (liftCircle L h) z)
      rw [hKap z, hN1' z, hNorm]; ring
    · have hD : liftCircle L (holderProfileDerivCLM L 2 ν (littleToHolderCLM L 3 ν h)) z =
          deriv (liftCircle L h) z := congrFun (liftCircle_holderProfileDerivCLM _) z
      have hK := hKap z
      have hN := hN1' z
      change γ * (liftCircle L (curvatureProfileAt hν₀ hν₁ h₀ hh₀ h) z *
          liftCircle L (holderProfileDerivCLM L 2 ν (littleToHolderCLM L 3 ν h)) z *
          liftCircle L (normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h) z) =
        (-γ * curvature h z) * (-deriv (liftCircle L h) z / normalFactor (liftCircle L h) z)
      rw [hK, hD, hN]; ring
  exact hEqW

/-! ### 3. Pulled Stokes operator on the fixed cylinder and `AnalyticAt` -/

section PulledStokes

private def compLeftJetCLM (j : ℕ) {F G : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : F →L[ℝ] G) :
    SpatialJet Cartesian F j →L[ℝ] SpatialJet Cartesian G j :=
  LinearMap.mkContinuous
    ({ toFun := fun m ↦ φ.compContinuousMultilinearMap m
       map_add' := fun _ _ ↦ by ext v; simp
       map_smul' := fun _ _ ↦ by ext v; simp } :
      SpatialJet Cartesian F j →ₗ[ℝ] SpatialJet Cartesian G j)
    ‖φ‖
    (fun m ↦ ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦
      (φ.le_opNorm (m v)).trans ((mul_le_mul_of_nonneg_left (m.le_opNorm v) (norm_nonneg φ)).trans_eq
        (mul_assoc _ _ _).symm))

@[simp] private theorem compLeftJetCLM_apply (j : ℕ) {F G : Type} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G] (φ : F →L[ℝ] G)
    (m : SpatialJet Cartesian F j) (v : Fin j → Cartesian) :
    compLeftJetCLM j φ m v = φ (m v) := rfl

/-- Post-composition on `TubeJetTuple L k ν` by a continuous linear map `φ : F →L[ℝ] G`. -/
def tubeJetCompLeftCLM (L : ℝ) (k : ℕ) (ν : ℝ) {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : F →L[ℝ] G) :
    TubeJetTuple L k ν F →L[ℝ] TubeJetTuple L k ν G :=
  LinearMap.mkContinuous
    { toFun := fun u ↦
        ⟨fun j ↦ cylCompLeftCLM (σ := ν) (compLeftJetCLM j.val φ) (u.1 j),
          ⟨fun j x hx ↦ by
            have hU := u.2.1 j x hx
            have hxCl : x ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hx
            have hEq0 : (cylCompLeftCLM (σ := ν) (compLeftJetCLM j.val φ) (u.1 j.castSucc)).toCartesian =ᶠ[𝓝 x]
                (compLeftJetCLM j.val φ) ∘ (u.1 j.castSucc).toCartesian := by
              filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
              have hyCl := subset_cylinderClosure_of_mem_tube hy
              simp only [Function.comp_apply, CylinderHolder.toCartesian_apply_mem _ hyCl,
                cylCompLeftCLM_apply]
            refine (((compLeftJetCLM j.val φ).hasFDerivAt.comp x hU).congr_of_eventuallyEq
              hEq0).congr_fderiv ?_
            ext dx w
            rw [ContinuousLinearMap.comp_apply, CylinderHolder.toCartesian_apply_mem _ hxCl,
              CylinderHolder.toCartesian_apply_mem _ hxCl, continuousMultilinearCurryLeftEquiv_apply,
              compLeftJetCLM_apply, continuousMultilinearCurryLeftEquiv_apply]
            rfl,
          fun j x ↦ by
            simp only [cylCompLeftCLM_apply, u.2.2 j x]⟩⟩
      map_add' := fun u v ↦ Subtype.ext (funext fun j ↦ by
        change cylCompLeftCLM (compLeftJetCLM j.val φ) (u.1 j + v.1 j) =
          cylCompLeftCLM (compLeftJetCLM j.val φ) (u.1 j) +
          cylCompLeftCLM (compLeftJetCLM j.val φ) (v.1 j)
        exact map_add _ _ _)
      map_smul' := fun r u ↦ Subtype.ext (funext fun j ↦ by
        change cylCompLeftCLM (compLeftJetCLM j.val φ) (r • u.1 j) =
          r • cylCompLeftCLM (compLeftJetCLM j.val φ) (u.1 j)
        exact map_smul _ _ _) }
    (2 * ‖φ‖ + 1)
    (fun u ↦ by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun j ↦ ?_
      change ‖cylCompLeftCLM (compLeftJetCLM j.val φ) (u.1 j)‖ ≤ _
      have h1 := (cylCompLeftCLM (σ := ν) (compLeftJetCLM j.val φ)).le_opNorm (u.1 j)
      have hC := norm_cylCompLeftCLM_le (σ := ν) (compLeftJetCLM j.val φ)
      have hJ : ‖compLeftJetCLM j.val φ‖ ≤ ‖φ‖ :=
        LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _
      calc
        ‖cylCompLeftCLM (compLeftJetCLM j.val φ) (u.1 j)‖
            ≤ ‖cylCompLeftCLM (compLeftJetCLM j.val φ)‖ * ‖u.1 j‖ := h1
        _ ≤ (2 * ‖compLeftJetCLM j.val φ‖) * ‖u.1 j‖ :=
            mul_le_mul_of_nonneg_right hC (norm_nonneg _)
        _ ≤ (2 * ‖φ‖) * ‖u.1 j‖ := by gcongr
        _ ≤ (2 * ‖φ‖ + 1) * ‖u‖ := by
          have h2 : ‖u.1 j‖ ≤ ‖u‖ := norm_le_pi_norm u.1 j
          nlinarith [norm_nonneg (u.1 j), norm_nonneg φ, norm_nonneg u])

@[simp] theorem tubeVal_tubeJetCompLeftCLM {L : ℝ} {k : ℕ} {ν : ℝ} {F G : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    (φ : F →L[ℝ] G) (u : TubeJetTuple L k ν F) (x : ↥cylinderClosure) :
    tubeVal (tubeJetCompLeftCLM L k ν φ u) x = φ (tubeVal u x) := by
  change cylCompLeftCLM (compLeftJetCLM 0 φ) (u.1 ⟨0, Nat.zero_lt_succ k⟩) x Fin.elim0 = _
  rw [cylCompLeftCLM_apply, compLeftJetCLM_apply]
  rfl

/-- Truncate a `TubeJetTuple L (k + 1) ν F` to `TubeJetTuple L k ν F`. -/
def tubeDropCLM (L : ℝ) (k : ℕ) (ν : ℝ) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℝ F] :
    TubeJetTuple L (k + 1) ν F →L[ℝ] TubeJetTuple L k ν F :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨fun j ↦ u.1 j.castSucc, ⟨fun j x hx ↦ u.2.1 j.castSucc x hx,
        fun j x ↦ u.2.2 j.castSucc x⟩⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun u ↦ by
      rw [one_mul]
      exact (pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun j ↦ norm_le_pi_norm u.1 j.castSucc)

@[simp] theorem tubeVal_tubeDropCLM {L : ℝ} {k : ℕ} {ν : ℝ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (u : TubeJetTuple L (k + 1) ν F)
    (x : ↥cylinderClosure) :
    tubeVal (tubeDropCLM L k ν F u) x = tubeVal u x := rfl

private def tubeJet0BilinStep (L ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 0 ν A) :
    TubeJetTuple L 0 ν B →ₗ[ℝ] ((j : Fin (0 + 1)) → CylinderHolder ν (SpatialJet Cartesian C j.val)) where
  toFun b j := match j with
    | ⟨0, _⟩ => cylBilinCLM (σ := ν) (bilin0CLM m) (tubeValueCLM L 0 ν A a) (tubeValueCLM L 0 ν B b)
  map_add' b₁ b₂ := funext fun j ↦ match j with
    | ⟨0, _⟩ => by dsimp only; rw [Pi.add_apply]; dsimp only; rw [map_add, map_add]
  map_smul' r b := funext fun j ↦ match j with
    | ⟨0, _⟩ => by dsimp only; rw [Pi.smul_apply]; dsimp only; rw [map_smul, map_smul]; rfl

private def tubeJet0BilinBound (L ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C) : ℝ :=
  3 * ‖m‖ * ‖tubeValueCLM L 0 ν A‖ * ‖tubeValueCLM L 0 ν B‖

private def tubeJet0BilinCLM_fn (L ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C) :
    TubeJetTuple L 0 ν A →ₗ[ℝ] TubeJetTuple L 0 ν B →ₗ[ℝ] TubeJetTuple L 0 ν C :=
  let vA := tubeValueCLM L 0 ν A
  let vB := tubeValueCLM L 0 ν B
  let hMem (a : TubeJetTuple L 0 ν A) (b : TubeJetTuple L 0 ν B) :
      tubeJet0BilinStep L ν m a b ∈ tubeJetSubmodule L 0 ν C := by
    refine ⟨fun j ↦ j.elim0, fun j x ↦ ?_⟩
    fin_cases j
    have hPerA0 : vA a (shiftCylinderClosure L x) = vA a x := by
      rw [tubeValueCLM_apply, tubeValueCLM_apply]
      exact congrArg (fun m ↦ m Fin.elim0) (a.2.2 0 x)
    have hPerB0 : vB b (shiftCylinderClosure L x) = vB b x := by
      rw [tubeValueCLM_apply, tubeValueCLM_apply]
      exact congrArg (fun m ↦ m Fin.elim0) (b.2.2 0 x)
    dsimp only [tubeJet0BilinStep]
    change cylBilinCLM (bilin0CLM m) (vA a) (vB b) (shiftCylinderClosure L x) =
      cylBilinCLM (bilin0CLM m) (vA a) (vB b) x
    rw [cylBilinCLM_apply, cylBilinCLM_apply, hPerA0, hPerB0]
  let step (a : TubeJetTuple L 0 ν A) : TubeJetTuple L 0 ν B →ₗ[ℝ] TubeJetTuple L 0 ν C :=
    { toFun := fun b ↦ ⟨tubeJet0BilinStep L ν m a b, hMem a b⟩
      map_add' := fun b₁ b₂ ↦ Subtype.ext ((tubeJet0BilinStep L ν m a).map_add b₁ b₂)
      map_smul' := fun r b ↦ Subtype.ext ((tubeJet0BilinStep L ν m a).map_smul r b) }
  { toFun := step
    map_add' := fun a₁ a₂ ↦ LinearMap.ext fun b ↦ Subtype.ext (funext fun j ↦ by
      fin_cases j
      change cylBilinCLM (bilin0CLM m) (vA (a₁ + a₂)) (vB b) =
        cylBilinCLM (bilin0CLM m) (vA a₁) (vB b) + cylBilinCLM (bilin0CLM m) (vA a₂) (vB b)
      rw [map_add, map_add]; rfl)
    map_smul' := fun r a ↦ LinearMap.ext fun b ↦ Subtype.ext (funext fun j ↦ by
      fin_cases j
      change cylBilinCLM (bilin0CLM m) (vA (r • a)) (vB b) =
        r • cylBilinCLM (bilin0CLM m) (vA a) (vB b)
      rw [map_smul, map_smul]; rfl) }

private theorem tubeJet0BilinCLM_fn_norm_le {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 0 ν A) (b : TubeJetTuple L 0 ν B) :
    ‖tubeJet0BilinCLM_fn L ν m a b‖ ≤ tubeJet0BilinBound L ν m * ‖a‖ * ‖b‖ := by
  let vA := tubeValueCLM L 0 ν A
  let vB := tubeValueCLM L 0 ν B
  let Ctot : ℝ := tubeJet0BilinBound L ν m
  have hCtot : 0 ≤ Ctot := by dsimp only [Ctot, tubeJet0BilinBound]; positivity
  have hEq : ‖tubeJet0BilinCLM_fn L ν m a b‖ = ‖tubeJet0BilinStep L ν m a b‖ := rfl
  rw [hEq, Pi.norm_def]
  have hBd : ‖tubeJet0BilinStep L ν m a b 0‖ ≤ Ctot * ‖a‖ * ‖b‖ := by
    dsimp only [tubeJet0BilinStep]
    calc
      ‖cylBilinCLM (bilin0CLM m) (vA a) (vB b)‖
          ≤ 3 * ‖m‖ * ‖vA a‖ * ‖vB b‖ :=
            norm_cylBilinCLM_apply_le (bilin0CLM m) ‖m‖ (norm_nonneg m)
              (bilin0CLM_apply_le m) (vA a) (vB b)
      _ ≤ 3 * ‖m‖ * (‖vA‖ * ‖a‖) * (‖vB‖ * ‖b‖) := by
          gcongr
          · exact vA.le_opNorm a
          · exact vB.le_opNorm b
      _ = Ctot * ‖a‖ * ‖b‖ := by dsimp only [Ctot, tubeJet0BilinBound]; ring
  have hSup : (Finset.univ.sup fun j : Fin (0 + 1) ↦ ‖tubeJet0BilinStep L ν m a b j‖₊) ≤
      ⟨Ctot * ‖a‖ * ‖b‖, by positivity⟩ := by
    refine Finset.sup_le fun j _ ↦ ?_
    fin_cases j
    exact Subtype.mk_le_mk.mpr hBd
  exact NNReal.coe_le_coe.mpr hSup

/-- Continuous bilinear multiplication on `TubeJetTuple L 0 ν`. -/
def tubeJet0BilinCLM (L ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C) :
    TubeJetTuple L 0 ν A →L[ℝ] TubeJetTuple L 0 ν B →L[ℝ] TubeJetTuple L 0 ν C :=
  LinearMap.mkContinuous₂ (tubeJet0BilinCLM_fn L ν m) (tubeJet0BilinBound L ν m)
    (tubeJet0BilinCLM_fn_norm_le m)

private theorem norm_tubeJet0BilinCLM_le {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 0 ν A) (b : TubeJetTuple L 0 ν B) :
    ‖tubeJet0BilinCLM L ν m a b‖ ≤ tubeJet0BilinBound L ν m * ‖a‖ * ‖b‖ :=
  tubeJet0BilinCLM_fn_norm_le m a b

private theorem norm_tubeJet1BilinCLM_le {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 1 ν A) (b : TubeJetTuple L 1 ν B) :
    ‖tubeJet1BilinCLM L ν m a b‖ ≤ tubeJet1BilinBound L ν m * ‖a‖ * ‖b‖ :=
  norm_tubeJet1BilinAmb_le L ν m a b

private theorem tubeJet0BilinBound_nonneg (L ν : ℝ) {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C) :
    0 ≤ tubeJet0BilinBound L ν m := by
  dsimp only [tubeJet0BilinBound]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg m))
    (norm_nonneg (tubeValueCLM L 0 ν A))) (norm_nonneg (tubeValueCLM L 0 ν B))

@[simp] theorem tubeVal_tubeJet0BilinCLM {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 0 ν A) (b : TubeJetTuple L 0 ν B) (x : ↥cylinderClosure) :
    tubeVal (tubeJet0BilinCLM L ν m a b) x = m (tubeVal a x) (tubeVal b x) := by
  have h1 : tubeVal (tubeJet0BilinCLM L ν m a b) x =
      cylBilinCLM (bilin0CLM m) (tubeValueCLM L 0 ν A a) (tubeValueCLM L 0 ν B b) x Fin.elim0 := rfl
  rw [h1, cylBilinCLM_apply]
  dsimp only [bilin0CLM]
  simp [tubeValueCLM_apply]

private theorem tubeJet0BilinCLM_add_left {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a₁ a₂ : TubeJetTuple L 0 ν A) (b : TubeJetTuple L 0 ν B) :
    tubeJet0BilinCLM L ν m (a₁ + a₂) b =
      tubeJet0BilinCLM L ν m a₁ b + tubeJet0BilinCLM L ν m a₂ b := by
  have h := ContinuousLinearMap.map_add (tubeJet0BilinCLM L ν m) a₁ a₂
  exact ContinuousLinearMap.ext_iff.mp h b

private theorem tubeJet0BilinCLM_smul_left {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (r : ℝ) (a : TubeJetTuple L 0 ν A) (b : TubeJetTuple L 0 ν B) :
    tubeJet0BilinCLM L ν m (r • a) b = r • tubeJet0BilinCLM L ν m a b := by
  have h := ContinuousLinearMap.map_smul (tubeJet0BilinCLM L ν m) r a
  exact ContinuousLinearMap.ext_iff.mp h b

private theorem tubeJet0BilinCLM_add_right {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (a : TubeJetTuple L 0 ν A) (b₁ b₂ : TubeJetTuple L 0 ν B) :
    tubeJet0BilinCLM L ν m a (b₁ + b₂) =
      tubeJet0BilinCLM L ν m a b₁ + tubeJet0BilinCLM L ν m a b₂ :=
  ContinuousLinearMap.map_add (tubeJet0BilinCLM L ν m a) b₁ b₂

private theorem tubeJet0BilinCLM_smul_right {L ν : ℝ} {A B C : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] (m : A →L[ℝ] B →L[ℝ] C)
    (r : ℝ) (a : TubeJetTuple L 0 ν A) (b : TubeJetTuple L 0 ν B) :
    tubeJet0BilinCLM L ν m a (r • b) = r • tubeJet0BilinCLM L ν m a b :=
  ContinuousLinearMap.map_smul (tubeJet0BilinCLM L ν m a) r b

/-- Constant `TubeJetTuple L 1 ν F`. -/
def tubeJet1Const (L ν : ℝ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    TubeJetTuple L 1 ν F :=
  ⟨fun j ↦ match j with
    | 0 => cylConst ν ((continuousMultilinearCurryFin0 ℝ Cartesian F).symm c)
    | 1 => cylConst ν 0,
    ⟨fun j x hx ↦ by
      fin_cases j
      have hEq : (cylConst ν ((continuousMultilinearCurryFin0 ℝ Cartesian F).symm c)).toCartesian =ᶠ[𝓝 x]
          fun _ ↦ (continuousMultilinearCurryFin0 ℝ Cartesian F).symm c := by
        filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
        rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy)]
        rfl
      refine ((hasFDerivAt_const _ x).congr_of_eventuallyEq hEq).congr_fderiv ?_
      ext dx w
      rw [zero_apply, continuousMultilinearCurryLeftEquiv_apply,
        CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hx)]
      rfl,
    fun j x ↦ by fin_cases j <;> rfl⟩⟩

@[simp] theorem tubeVal_tubeJet1Const {L ν : ℝ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (x : ↥cylinderClosure) :
    tubeVal (tubeJet1Const L ν c) x = c := rfl

private theorem norm_cylinderClosure_coord_le_one (x : ↥cylinderClosure) (i : Fin 2) :
    |x.1 i.castSucc| ≤ 1 := by
  have hx := (mem_cylinderClosure_iff x.1).mp x.2
  have h1 : |x.1 i.castSucc| ≤ ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ := by
    fin_cases i
    · exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (WithLp.toLp 2 ![x.1 0, x.1 1]) 0)
    · exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (WithLp.toLp 2 ![x.1 0, x.1 1]) 1)
  exact h1.trans hx

private theorem sub_coord_holder_le {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (x y : ↥cylinderClosure) (i : Fin 2) :
    |x.1 i.castSucc - y.1 i.castSucc| ≤ 2 * dist x.1 y.1 ^ ν := by
  have hLe : |x.1 i.castSucc - y.1 i.castSucc| ≤ 2 := by
    calc
      |x.1 i.castSucc - y.1 i.castSucc| ≤ |x.1 i.castSucc| + |y.1 i.castSucc| := abs_sub _ _
      _ ≤ 1 + 1 := add_le_add (norm_cylinderClosure_coord_le_one x i) (norm_cylinderClosure_coord_le_one y i)
      _ = 2 := by ring
  have hLip : |x.1 i.castSucc - y.1 i.castSucc| ≤ dist x.1 y.1 := by
    rw [dist_eq_norm]
    exact (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le (x.1 - y.1) i.castSucc)
  by_cases hd : dist x.1 y.1 ≤ 1
  · have hPow : dist x.1 y.1 ≤ dist x.1 y.1 ^ ν := by
      by_cases hd0 : dist x.1 y.1 = 0
      · rw [hd0]; exact Real.rpow_nonneg le_rfl _
      · have hd_pos : 0 < dist x.1 y.1 := lt_of_le_of_ne dist_nonneg (Ne.symm hd0)
        simpa using Real.rpow_le_rpow_of_exponent_ge hd_pos hd hν₁
    calc
      |x.1 i.castSucc - y.1 i.castSucc| ≤ dist x.1 y.1 := hLip
      _ ≤ 1 * dist x.1 y.1 ^ ν := by rw [one_mul]; exact hPow
      _ ≤ 2 * dist x.1 y.1 ^ ν := by gcongr; norm_num
  · have hPow : (1 : ℝ) ≤ dist x.1 y.1 ^ ν :=
      Real.one_le_rpow (lt_of_not_ge hd).le hν₀
    calc
      |x.1 i.castSucc - y.1 i.castSucc| ≤ 2 := hLe
      _ = 2 * 1 := (mul_one _).symm
      _ ≤ 2 * dist x.1 y.1 ^ ν := by gcongr

private def radialBaseLin : Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    ({ toFun := fun v ↦ WithLp.toLp 2 ![0, 0, v 2]
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } :
      Cartesian →ₗ[ℝ] Cartesian)
    1
    (fun v ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp; positivity)

private def radialALinMap (a : ℝ) : Cartesian →ₗ[ℝ] Cartesian where
  toFun v := WithLp.toLp 2 ![a * v 0, a * v 1, 0]
  map_add' _ _ := PiLp.ext fun i ↦ by fin_cases i <;> simp [mul_add]
  map_smul' _ _ := PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring

private theorem radialALinMap_bound (a : ℝ) (v : Cartesian) :
    ‖radialALinMap a v‖ ≤ |a| * ‖v‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (abs_nonneg _) (norm_nonneg _)), mul_pow,
    sq_abs, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp [radialALinMap]; nlinarith [sq_nonneg (v 2), sq_nonneg a]

private def radialAOp (a : ℝ) : Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous (radialALinMap a) |a| (radialALinMap_bound a)

private def radialALin : ℝ →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  LinearMap.mkContinuous
    ({ toFun := radialAOp
       map_add' := fun a₁ a₂ ↦ ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ by
         fin_cases i <;> simp [radialAOp, radialALinMap, add_mul]
       map_smul' := fun r a ↦ ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ by
         fin_cases i <;> simp [radialAOp, radialALinMap] <;> ring } :
      ℝ →ₗ[ℝ] (Cartesian →L[ℝ] Cartesian))
    1
    (fun a ↦ by
      rw [one_mul, Real.norm_eq_abs]
      exact LinearMap.mkContinuous_norm_le (radialALinMap a) (abs_nonneg a) (radialALinMap_bound a))

private def radialBMatMap (x : Cartesian) : Cartesian →ₗ[ℝ] Cartesian where
  toFun v := WithLp.toLp 2 ![x 0 * v 2, x 1 * v 2, 0]
  map_add' _ _ := PiLp.ext fun i ↦ by fin_cases i <;> simp [mul_add]
  map_smul' _ _ := PiLp.ext fun i ↦ by fin_cases i <;> simp <;> ring

private theorem radialBMatMap_bound (x v : Cartesian) :
    ‖radialBMatMap x v‖ ≤ ‖x‖ * ‖v‖ := by
  have hSq : (x 0 * v 2) ^ 2 + (x 1 * v 2) ^ 2 ≤ (‖x‖ * ‖v‖) ^ 2 := by
    have hX : x 0 ^ 2 + x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; linarith [sq_nonneg (x 2)]
    have hV : v 2 ^ 2 ≤ ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      linarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    calc
      (x 0 * v 2) ^ 2 + (x 1 * v 2) ^ 2 = (x 0 ^ 2 + x 1 ^ 2) * v 2 ^ 2 := by ring
      _ ≤ ‖x‖ ^ 2 * ‖v‖ ^ 2 := by gcongr
      _ = (‖x‖ * ‖v‖) ^ 2 := by ring
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three]
  simpa [radialBMatMap] using hSq

private def radialBMatOp (x : Cartesian) : Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous (radialBMatMap x) ‖x‖ (radialBMatMap_bound x)

private def radialBMatLinMap : Cartesian →ₗ[ℝ] (Cartesian →L[ℝ] Cartesian) where
  toFun := radialBMatOp
  map_add' _ _ := ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ by
    fin_cases i <;> simp [radialBMatOp, radialBMatMap, add_mul]
  map_smul' _ _ := ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ by
    fin_cases i <;> simp [radialBMatOp, radialBMatMap] <;> ring

private theorem radialBMatLinMap_bound (x : Cartesian) :
    ‖radialBMatLinMap x‖ ≤ 1 * ‖x‖ := by
  rw [one_mul]
  exact LinearMap.mkContinuous_norm_le (radialBMatMap x) (norm_nonneg x) (radialBMatMap_bound x)

private def radialBMatLin : Cartesian →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  { toLinearMap := radialBMatLinMap
    cont := AddMonoidHomClass.continuous_of_bound radialBMatLinMap 1 radialBMatLinMap_bound }

private def proj12CLM : Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    ({ toFun := fun y ↦ WithLp.toLp 2 ![y 0, y 1, 0]
       map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp
       map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp } :
      Cartesian →ₗ[ℝ] Cartesian)
    1
    (fun y ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp; positivity)

private theorem norm_le_one_of_mem_cylinderClosure_trans (x : ↥cylinderClosure) :
    ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ ≤ 1 :=
  (mem_cylinderClosure_iff x.1).mp x.2

private def radialCoordTube (L : ℝ) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    TubeJetTuple L 1 ν (Cartesian →L[ℝ] Cartesian) :=
  let M₀ : SpatialJet Cartesian (Cartesian →L[ℝ] Cartesian) 1 :=
    (continuousMultilinearCurryFin1 ℝ Cartesian (Cartesian →L[ℝ] Cartesian)).symm
      (radialBMatLin.comp proj12CLM)
  let g₀ : ↥cylinderClosure → SpatialJet Cartesian (Cartesian →L[ℝ] Cartesian) 0 :=
    fun x ↦ (continuousMultilinearCurryFin0 ℝ Cartesian _).symm
      (radialBMatLin (proj12CLM x.1))
  have hg₀Cont : Continuous g₀ :=
    (continuousMultilinearCurryFin0 ℝ Cartesian _).symm.continuous.comp
      (radialBMatLin.continuous.comp (proj12CLM.continuous.comp continuous_subtype_val))
  have hg₀Bd : ∀ x : ↥cylinderClosure, ‖g₀ x‖ ≤ 1 := fun x ↦ by
    change ‖(continuousMultilinearCurryFin0 ℝ Cartesian _).symm (radialBMatLin (proj12CLM x.1))‖ ≤ 1
    rw [LinearIsometryEquiv.norm_map]
    refine (radialBMatLinMap_bound (proj12CLM x.1)).trans ?_
    have hN : ‖proj12CLM x.1‖ = ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
      simp [proj12CLM]
    calc
      1 * ‖proj12CLM x.1‖ = ‖(WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse)‖ := by rw [one_mul, hN]
      _ ≤ 1 := norm_le_one_of_mem_cylinderClosure_trans x
  have hg₀Hol : ∀ x y : ↥cylinderClosure, ‖g₀ x - g₀ y‖ ≤ 4 * dist x.1 y.1 ^ ν := fun x y ↦ by
    have hSub : g₀ x - g₀ y = (continuousMultilinearCurryFin0 ℝ Cartesian _).symm
        (radialBMatLin (proj12CLM (x.1 - y.1))) :=
      ContinuousMultilinearMap.ext fun _ ↦ ContinuousLinearMap.ext fun v ↦
        PiLp.ext fun i ↦ by
          fin_cases i <;> simp [g₀, proj12CLM, radialBMatLin, radialBMatLinMap, radialBMatOp,
            radialBMatMap, sub_mul]
    rw [hSub, LinearIsometryEquiv.norm_map]
    refine (radialBMatLinMap_bound (proj12CLM (x.1 - y.1))).trans ?_
    have hV : ‖proj12CLM (x.1 - y.1)‖ ≤ 4 * dist x.1 y.1 ^ ν := by
      have h0 : |x.1 0 - y.1 0| ≤ 2 * dist x.1 y.1 ^ ν := sub_coord_holder_le hν₀ hν₁ x y 0
      have h1 : |x.1 1 - y.1 1| ≤ 2 * dist x.1 y.1 ^ ν := sub_coord_holder_le hν₀ hν₁ x y 1
      have hN : ‖proj12CLM (x.1 - y.1)‖ ≤ |x.1 0 - y.1 0| + |x.1 1 - y.1 1| := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
          Fin.sum_univ_three]
        simp [proj12CLM]
        rw [← sq_abs (x.1 0 - y.1 0), ← sq_abs (x.1 1 - y.1 1)]
        nlinarith [abs_nonneg (x.1 0 - y.1 0), abs_nonneg (x.1 1 - y.1 1)]
      exact hN.trans ((add_le_add h0 h1).trans_eq (by ring))
    calc
      1 * ‖proj12CLM (x.1 - y.1)‖ ≤ 1 * (4 * dist x.1 y.1 ^ ν) :=
        mul_le_mul_of_nonneg_left hV zero_le_one
      _ = 4 * dist x.1 y.1 ^ ν := one_mul _
  let ch0 := CylinderHolder.ofBounds hg₀Cont 1 4 zero_le_one (by norm_num) hg₀Bd hg₀Hol
  let ch1 := cylConst ν M₀
  ⟨fun j ↦ match j with | 0 => ch0 | 1 => ch1,
    ⟨fun j x hx ↦ by
      fin_cases j
      have hxCl := subset_cylinderClosure_of_mem_tube hx
      have hEq : ch0.toCartesian =ᶠ[𝓝 x]
          ((continuousMultilinearCurryFin0 ℝ Cartesian _).symm.toLinearIsometry.toContinuousLinearMap.comp
            (radialBMatLin.comp proj12CLM)) := by
        filter_upwards [isOpen_cylinderTube.mem_nhds hx] with y hy
        rw [CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy)]
        rfl
      have hLin := (((continuousMultilinearCurryFin0 ℝ Cartesian _).symm.toLinearIsometry.toContinuousLinearMap.comp
        (radialBMatLin.comp proj12CLM)).hasFDerivAt (x := x)).congr_of_eventuallyEq hEq
      refine hLin.congr_fderiv ?_
      ext dx w
      rw [CylinderHolder.toCartesian_apply_mem _ hxCl, continuousMultilinearCurryLeftEquiv_apply]
      rfl,
    fun j x ↦ by
      fin_cases j
      · change g₀ (shiftCylinderClosure L x) = g₀ x
        have hP : proj12CLM (shiftCylinderClosure L x).1 = proj12CLM x.1 :=
          PiLp.ext fun i ↦ by fin_cases i <;> simp [proj12CLM, shiftCylinderClosure, axialShift]
        exact congrArg (fun y ↦ (continuousMultilinearCurryFin0 ℝ Cartesian _).symm (radialBMatLin y)) hP
      · rfl⟩⟩

private theorem tubeVal_radialCoordTube (L : ℝ) {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (x : ↥cylinderClosure) :
    tubeVal (radialCoordTube L hν₀ hν₁) x = radialBMatLin (proj12CLM x.1) := rfl

private def stokesCompCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) →L[ℝ]
    (Cartesian →L[ℝ] Cartesian) :=
  ContinuousLinearMap.compL ℝ Cartesian Cartesian Cartesian

private def smulIdCLM : ℝ →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  LinearMap.mkContinuous
    ({ toFun := fun r ↦ r • ContinuousLinearMap.id ℝ Cartesian
       map_add' := fun r₁ r₂ ↦ ContinuousLinearMap.ext fun v ↦ by simp [add_smul]
       map_smul' := fun s r ↦ ContinuousLinearMap.ext fun v ↦ by simp [mul_smul] } :
      ℝ →ₗ[ℝ] (Cartesian →L[ℝ] Cartesian))
    1
    (fun r ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ by
      change ‖r • v‖ ≤ 1 * ‖r‖ * ‖v‖
      rw [one_mul]
      exact norm_smul_le r v)

private def invJacBMap (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →ₗ[ℝ] TubeJetTuple L 1 ν (Cartesian →L[ℝ] Cartesian) where
  toFun b := tubeJet1BilinCLM L ν (A := Cartesian →L[ℝ] Cartesian)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM
    (tubeJetCompLeftCLM L 1 ν smulIdCLM (axialLiftTube1CLM L hν₀ hν₁ b))
    (radialCoordTube L hν₀ hν₁)
  map_add' b₁ b₂ :=
    let f := (tubeJetCompLeftCLM L 1 ν smulIdCLM).comp (axialLiftTube1CLM L hν₀ hν₁)
    let r := radialCoordTube L hν₀ hν₁
    (congrArg (fun u ↦ tubeJet1BilinCLM L ν (A := Cartesian →L[ℝ] Cartesian)
        (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM u r)
      (ContinuousLinearMap.map_add f b₁ b₂)).trans
      (tubeJet1BilinCLM_add_left (A := Cartesian →L[ℝ] Cartesian)
        (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian)
        stokesCompCLM (f b₁) (f b₂) r)
  map_smul' s b :=
    let f := (tubeJetCompLeftCLM L 1 ν smulIdCLM).comp (axialLiftTube1CLM L hν₀ hν₁)
    let r := radialCoordTube L hν₀ hν₁
    (congrArg (fun u ↦ tubeJet1BilinCLM L ν (A := Cartesian →L[ℝ] Cartesian)
        (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM u r)
      (ContinuousLinearMap.map_smul f s b)).trans
      (tubeJet1BilinCLM_smul_left (A := Cartesian →L[ℝ] Cartesian)
        (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian)
        stokesCompCLM s (f b) r)

private def invJacBCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →L[ℝ] TubeJetTuple L 1 ν (Cartesian →L[ℝ] Cartesian) :=
  { toLinearMap := invJacBMap L hν₀ hν₁
    cont := AddMonoidHomClass.continuous_of_bound (invJacBMap L hν₀ hν₁)
      (tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
        (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
        ‖(tubeJetCompLeftCLM L 1 ν smulIdCLM).comp (axialLiftTube1CLM L hν₀ hν₁)‖ *
        ‖radialCoordTube L hν₀ hν₁‖)
      fun b ↦ by
        have hB : 0 ≤ tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
            (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM := by
          dsimp only [tubeJet1BilinBound]; positivity
        calc
          ‖invJacBMap L hν₀ hν₁ b‖
              ≤ tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
                  (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
                  ‖((tubeJetCompLeftCLM L 1 ν smulIdCLM).comp (axialLiftTube1CLM L hν₀ hν₁)) b‖ *
                  ‖radialCoordTube L hν₀ hν₁‖ :=
                norm_tubeJet1BilinCLM_le (A := Cartesian →L[ℝ] Cartesian)
                  (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian)
                  stokesCompCLM _ _
          _ ≤ tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
                  (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
                  (‖(tubeJetCompLeftCLM L 1 ν smulIdCLM).comp (axialLiftTube1CLM L hν₀ hν₁)‖ * ‖b‖) *
                  ‖radialCoordTube L hν₀ hν₁‖ := by
              gcongr
              exact ((tubeJetCompLeftCLM L 1 ν smulIdCLM).comp
                (axialLiftTube1CLM L hν₀ hν₁)).le_opNorm b
          _ = (tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
                  (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
                  ‖(tubeJetCompLeftCLM L 1 ν smulIdCLM).comp (axialLiftTube1CLM L hν₀ hν₁)‖ *
                  ‖radialCoordTube L hν₀ hν₁‖) * ‖b‖ := by ring }

/-- Inverse Jacobian `TubeJetTuple L 1 ν (Cartesian →L[ℝ] Cartesian)` from axial profiles `(a, b)`. -/
def invJacTube (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (a b : HolderProfile L 1 ν) : TubeJetTuple L 1 ν (Cartesian →L[ℝ] Cartesian) :=
  let lift := axialLiftTube1CLM L hν₀ hν₁
  let partA := (tubeJetCompLeftCLM L 1 ν radialALin).comp lift
  tubeJet1Const L ν radialBaseLin + partA a + invJacBCLM L hν₀ hν₁ b

@[simp] theorem tubeVal_invJacTube {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (a b : HolderProfile L 1 ν) (x : ↥cylinderClosure) :
    tubeVal (invJacTube L hν₀ hν₁ a b) x =
      radialDifferential (liftCircle L a (x.1 2)) (liftCircle L b (x.1 2)) x.1 := by
  refine ContinuousLinearMap.ext fun v ↦ PiLp.ext fun i ↦ ?_
  dsimp only [invJacTube, invJacBCLM, invJacBMap, ContinuousLinearMap.comp_apply]
  change (tubeVal (tubeJet1Const L ν radialBaseLin) x v i +
      tubeVal (tubeJetCompLeftCLM L 1 ν radialALin (axialLiftTube1CLM L hν₀ hν₁ a)) x v i) +
    tubeVal (tubeJet1BilinCLM L ν (A := Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM
      (tubeJetCompLeftCLM L 1 ν smulIdCLM (axialLiftTube1CLM L hν₀ hν₁ b))
      (radialCoordTube L hν₀ hν₁)) x v i = _
  rw [tubeVal_tubeJet1Const, tubeVal_tubeJetCompLeftCLM, tubeVal_tubeJet1BilinCLM,
    tubeVal_tubeJetCompLeftCLM, tubeVal_axialLiftTube1CLM, tubeVal_axialLiftTube1CLM,
    tubeVal_radialCoordTube]
  fin_cases i <;>
    simp [stokesCompCLM, smulIdCLM, radialBaseLin, radialALin, radialAOp, radialALinMap,
      proj12CLM, radialBMatLin, radialBMatLinMap, radialBMatOp, radialBMatMap] <;>
    ring

private theorem analyticOnNhd_invJacTube {L : ℝ} [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    AnalyticOnNhd ℝ (fun ab : HolderProfile L 1 ν × HolderProfile L 1 ν ↦
      invJacTube L hν₀ hν₁ ab.1 ab.2) univ := fun ab _ ↦ by
  let lift := axialLiftTube1CLM L hν₀ hν₁
  let partA := (tubeJetCompLeftCLM L 1 ν radialALin).comp lift
  exact (analyticAt_const.add ((partA.analyticAt _).comp analyticAt_fst)).add
    (((invJacBCLM L hν₀ hν₁).analyticAt _).comp analyticAt_snd)

/-- Domain Banach space `(u, p, ℓ)` for the pulled Stokes operator on the unit cylinder. -/
@[ext] structure StokesPullDom (L ν : ℝ) where
  u : TubeVel L 2 ν
  p : TubePres L 1 ν
  ell : ℝ

noncomputable instance (L ν : ℝ) : Add (StokesPullDom L ν) where
  add x y := ⟨x.u + y.u, x.p + y.p, x.ell + y.ell⟩

noncomputable instance (L ν : ℝ) : Zero (StokesPullDom L ν) where
  zero := ⟨0, 0, 0⟩

noncomputable instance (L ν : ℝ) : Neg (StokesPullDom L ν) where
  neg x := ⟨-x.u, -x.p, -x.ell⟩

noncomputable instance (L ν : ℝ) : Sub (StokesPullDom L ν) where
  sub x y := ⟨x.u - y.u, x.p - y.p, x.ell - y.ell⟩

noncomputable instance (L ν : ℝ) : SMul ℝ (StokesPullDom L ν) where
  smul r x := ⟨r • x.u, r • x.p, r * x.ell⟩

noncomputable instance (L ν : ℝ) : AddCommGroup (StokesPullDom L ν) where
  add_assoc a b c := StokesPullDom.ext (add_assoc a.u b.u c.u) (add_assoc a.p b.p c.p)
    (add_assoc a.ell b.ell c.ell)
  zero_add a := StokesPullDom.ext (zero_add a.u) (zero_add a.p) (zero_add a.ell)
  add_zero a := StokesPullDom.ext (add_zero a.u) (add_zero a.p) (add_zero a.ell)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := StokesPullDom.ext (neg_add_cancel a.u) (neg_add_cancel a.p)
    (neg_add_cancel a.ell)
  add_comm a b := StokesPullDom.ext (add_comm a.u b.u) (add_comm a.p b.p) (add_comm a.ell b.ell)
  sub_eq_add_neg a b := StokesPullDom.ext (sub_eq_add_neg a.u b.u) (sub_eq_add_neg a.p b.p)
    (sub_eq_add_neg a.ell b.ell)

noncomputable instance (L ν : ℝ) : NormedAddCommGroup (StokesPullDom L ν) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x : StokesPullDom L ν ↦ ‖(x.u, x.p, x.ell)‖
      map_zero' := norm_zero (E := TubeVel L 2 ν × TubePres L 1 ν × ℝ)
      add_le' := fun x y ↦ norm_add_le (x.u, x.p, x.ell) (y.u, y.p, y.ell)
      neg' := fun x ↦ norm_neg (x.u, x.p, x.ell)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h := (norm_eq_zero (E := TubeVel L 2 ν × TubePres L 1 ν × ℝ)).mp hx
        exact StokesPullDom.ext (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)
          (congrArg (Prod.snd ∘ Prod.snd) h) }

noncomputable instance (L ν : ℝ) : NormedSpace ℝ (StokesPullDom L ν) where
  one_smul a := StokesPullDom.ext (one_smul ℝ a.u) (one_smul ℝ a.p) (one_mul a.ell)
  mul_smul r s a := StokesPullDom.ext (mul_smul r s a.u) (mul_smul r s a.p) (mul_assoc r s a.ell)
  smul_zero r := StokesPullDom.ext (Subtype.ext (Subtype.ext (funext fun _ ↦ smul_zero r)))
    (Subtype.ext (Subtype.ext (funext fun _ ↦ smul_zero r))) (mul_zero r)
  smul_add r a b := StokesPullDom.ext (smul_add r a.u b.u) (smul_add r a.p b.p)
    (mul_add r a.ell b.ell)
  add_smul r s a := StokesPullDom.ext (add_smul r s a.u) (add_smul r s a.p)
    (add_mul r s a.ell)
  zero_smul a := StokesPullDom.ext (zero_smul ℝ a.u) (zero_smul ℝ a.p) (zero_mul a.ell)
  norm_smul_le r a := by
    have h1 : ‖r • a.u‖ ≤ ‖r‖ * ‖a.u‖ := norm_smul_le r a.u.1
    have h2 : ‖r • a.p‖ ≤ ‖r‖ * ‖a.p‖ := norm_smul_le r a.p.1
    have h3 : ‖r * a.ell‖ ≤ ‖r‖ * ‖a.ell‖ := norm_mul_le r a.ell
    change max ‖r • a.u‖ (max ‖r • a.p‖ ‖r * a.ell‖) ≤ ‖r‖ * max ‖a.u‖ (max ‖a.p‖ ‖a.ell‖)
    simp only [max_le_iff]
    refine ⟨h1.trans (by gcongr; exact le_max_left _ _),
      h2.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)),
      h3.trans (by gcongr; exact (le_max_right _ _).trans (le_max_right _ _))⟩

private def domToProdLIE (L ν : ℝ) :
    StokesPullDom L ν ≃ₗᵢ[ℝ] TubeVel L 2 ν × TubePres L 1 ν × ℝ where
  toFun x := (x.u, x.p, x.ell)
  invFun y := ⟨y.1, y.2.1, y.2.2⟩
  left_inv x := by cases x; rfl
  right_inv y := by rcases y with ⟨_, _, _⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance (L ν : ℝ) : CompleteSpace (StokesPullDom L ν) :=
  ⟨fun {f} hf ↦ by
    obtain ⟨y, hy⟩ := CompleteSpace.complete (hf.map (domToProdLIE L ν).isometry.uniformContinuous)
    exact ⟨(domToProdLIE L ν).symm y,
      (Filter.Tendsto.comp ((domToProdLIE L ν).symm.continuous.tendsto y) hy).congr
        (fun x ↦ (domToProdLIE L ν).left_inv x)⟩⟩

/-- Codomain Banach space `(mom, div, wall, ax)` for the pulled Stokes operator. -/
@[ext] structure StokesPullCod (L ν : ℝ) where
  mom : TubeVel L 0 ν
  div : TubePres L 1 ν
  wall : WallProfile L ν
  ax : ℝ

noncomputable instance (L ν : ℝ) : Add (StokesPullCod L ν) where
  add x y := ⟨x.mom + y.mom, x.div + y.div, x.wall + y.wall, x.ax + y.ax⟩

noncomputable instance (L ν : ℝ) : Zero (StokesPullCod L ν) where
  zero := ⟨0, 0, 0, 0⟩

noncomputable instance (L ν : ℝ) : Neg (StokesPullCod L ν) where
  neg x := ⟨-x.mom, -x.div, -x.wall, -x.ax⟩

noncomputable instance (L ν : ℝ) : Sub (StokesPullCod L ν) where
  sub x y := ⟨x.mom - y.mom, x.div - y.div, x.wall - y.wall, x.ax - y.ax⟩

noncomputable instance (L ν : ℝ) : SMul ℝ (StokesPullCod L ν) where
  smul r x := ⟨r • x.mom, r • x.div, r • x.wall, r * x.ax⟩

@[simp] private theorem stokesPullCod_add_mom (L ν : ℝ) (x y : StokesPullCod L ν) :
    (x + y).mom = x.mom + y.mom := rfl
@[simp] private theorem stokesPullCod_add_div (L ν : ℝ) (x y : StokesPullCod L ν) :
    (x + y).div = x.div + y.div := rfl
@[simp] private theorem stokesPullCod_add_wall (L ν : ℝ) (x y : StokesPullCod L ν) :
    (x + y).wall = x.wall + y.wall := rfl
@[simp] private theorem stokesPullCod_add_ax (L ν : ℝ) (x y : StokesPullCod L ν) :
    (x + y).ax = x.ax + y.ax := rfl
@[simp] private theorem stokesPullCod_smul_mom (L ν : ℝ) (r : ℝ) (x : StokesPullCod L ν) :
    (r • x).mom = r • x.mom := rfl
@[simp] private theorem stokesPullCod_smul_div (L ν : ℝ) (r : ℝ) (x : StokesPullCod L ν) :
    (r • x).div = r • x.div := rfl
@[simp] private theorem stokesPullCod_smul_wall (L ν : ℝ) (r : ℝ) (x : StokesPullCod L ν) :
    (r • x).wall = r • x.wall := rfl
@[simp] private theorem stokesPullCod_smul_ax (L ν : ℝ) (r : ℝ) (x : StokesPullCod L ν) :
    (r • x).ax = r * x.ax := rfl

noncomputable instance (L ν : ℝ) : AddCommGroup (StokesPullCod L ν) where
  add_assoc a b c := StokesPullCod.ext (add_assoc a.mom b.mom c.mom) (add_assoc a.div b.div c.div)
    (add_assoc a.wall b.wall c.wall) (add_assoc a.ax b.ax c.ax)
  zero_add a := StokesPullCod.ext (zero_add a.mom) (zero_add a.div) (zero_add a.wall) (zero_add a.ax)
  add_zero a := StokesPullCod.ext (add_zero a.mom) (add_zero a.div) (add_zero a.wall) (add_zero a.ax)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := StokesPullCod.ext (neg_add_cancel a.mom) (neg_add_cancel a.div)
    (neg_add_cancel a.wall) (neg_add_cancel a.ax)
  add_comm a b := StokesPullCod.ext (add_comm a.mom b.mom) (add_comm a.div b.div)
    (add_comm a.wall b.wall) (add_comm a.ax b.ax)
  sub_eq_add_neg a b := StokesPullCod.ext (sub_eq_add_neg a.mom b.mom) (sub_eq_add_neg a.div b.div)
    (sub_eq_add_neg a.wall b.wall) (sub_eq_add_neg a.ax b.ax)

noncomputable instance (L ν : ℝ) : NormedAddCommGroup (StokesPullCod L ν) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun x : StokesPullCod L ν ↦ ‖(x.mom, x.div, x.wall, x.ax)‖
      map_zero' := norm_zero (E := TubeVel L 0 ν × TubePres L 1 ν × WallProfile L ν × ℝ)
      add_le' := fun x y ↦ norm_add_le (x.mom, x.div, x.wall, x.ax) (y.mom, y.div, y.wall, y.ax)
      neg' := fun x ↦ norm_neg (x.mom, x.div, x.wall, x.ax)
      eq_zero_of_map_eq_zero' := fun x hx ↦ by
        have h := (norm_eq_zero (E := TubeVel L 0 ν × TubePres L 1 ν × WallProfile L ν × ℝ)).mp hx
        exact StokesPullCod.ext (congrArg Prod.fst h) (congrArg (Prod.fst ∘ Prod.snd) h)
          (congrArg (Prod.fst ∘ Prod.snd ∘ Prod.snd) h)
          (congrArg (Prod.snd ∘ Prod.snd ∘ Prod.snd) h) }

noncomputable instance (L ν : ℝ) : NormedSpace ℝ (StokesPullCod L ν) where
  one_smul a := StokesPullCod.ext (one_smul ℝ a.mom) (one_smul ℝ a.div) (one_smul ℝ a.wall)
    (one_mul a.ax)
  mul_smul r s a := StokesPullCod.ext (mul_smul r s a.mom) (mul_smul r s a.div)
    (mul_smul r s a.wall) (mul_assoc r s a.ax)
  smul_zero r := StokesPullCod.ext (Subtype.ext (Subtype.ext (funext fun _ ↦ smul_zero r)))
    (Subtype.ext (Subtype.ext (funext fun _ ↦ smul_zero r))) (smul_zero r) (mul_zero r)
  smul_add r a b := StokesPullCod.ext (smul_add r a.mom b.mom) (smul_add r a.div b.div)
    (smul_add r a.wall b.wall) (mul_add r a.ax b.ax)
  add_smul r s a := StokesPullCod.ext (add_smul r s a.mom) (add_smul r s a.div)
    (add_smul r s a.wall) (add_mul r s a.ax)
  zero_smul a := StokesPullCod.ext (zero_smul ℝ a.mom) (zero_smul ℝ a.div) (zero_smul ℝ a.wall)
    (zero_mul a.ax)
  norm_smul_le r a := by
    have h1 : ‖r • a.mom‖ ≤ ‖r‖ * ‖a.mom‖ := norm_smul_le r a.mom.1
    have h2 : ‖r • a.div‖ ≤ ‖r‖ * ‖a.div‖ := norm_smul_le r a.div.1
    have h3 : ‖r • a.wall‖ ≤ ‖r‖ * ‖a.wall‖ := norm_smul_le r a.wall
    have h4 : ‖r * a.ax‖ ≤ ‖r‖ * ‖a.ax‖ := norm_mul_le r a.ax
    change max ‖r • a.mom‖ (max ‖r • a.div‖ (max ‖r • a.wall‖ ‖r * a.ax‖)) ≤
      ‖r‖ * max ‖a.mom‖ (max ‖a.div‖ (max ‖a.wall‖ ‖a.ax‖))
    simp only [max_le_iff]
    refine ⟨h1.trans (by gcongr; exact le_max_left _ _),
      h2.trans (by gcongr; exact (le_max_left _ _).trans (le_max_right _ _)),
      h3.trans (by gcongr; exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))),
      h4.trans (by gcongr; exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))⟩

private def codToProdLIE (L ν : ℝ) :
    StokesPullCod L ν ≃ₗᵢ[ℝ] TubeVel L 0 ν × TubePres L 1 ν × WallProfile L ν × ℝ where
  toFun x := (x.mom, x.div, x.wall, x.ax)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩
  left_inv x := by cases x; rfl
  right_inv y := by rcases y with ⟨_, _, _, _⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance (L ν : ℝ) : CompleteSpace (StokesPullCod L ν) :=
  ⟨fun {f} hf ↦ by
    obtain ⟨y, hy⟩ := CompleteSpace.complete (hf.map (codToProdLIE L ν).isometry.uniformContinuous)
    exact ⟨(codToProdLIE L ν).symm y,
      (Filter.Tendsto.comp ((codToProdLIE L ν).symm.continuous.tendsto y) hy).congr
        (fun x ↦ (codToProdLIE L ν).left_inv x)⟩⟩

private theorem tubeVel_zero_add (L : ℝ) (k : ℕ) (ν : ℝ) :
    (0 : TubeVel L k ν) = 0 + 0 :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ (zero_add 0).symm))

private theorem tubeVel_smul_zero (L : ℝ) (k : ℕ) (ν r : ℝ) :
    (0 : TubeVel L k ν) = r • 0 :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ (smul_zero r).symm))

private theorem tubePres_zero_add (L : ℝ) (k : ℕ) (ν : ℝ) :
    (0 : TubePres L k ν) = 0 + 0 :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ (zero_add 0).symm))

private theorem tubePres_smul_zero (L : ℝ) (k : ℕ) (ν r : ℝ) :
    (0 : TubePres L k ν) = r • 0 :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ (smul_zero r).symm))

private theorem stokesPullCod_mk_mom_norm (L ν : ℝ) (m : TubeVel L 0 ν) :
    ‖(⟨m, 0, 0, 0⟩ : StokesPullCod L ν)‖ = ‖m‖ := by
  change max ‖m‖ (max ‖(0 : TubeJetTuple L 1 ν ℝ)‖ (max ‖(0 : WallProfile L ν)‖ ‖(0 : ℝ)‖)) = ‖m‖
  rw [norm_zero (E := TubeJetTuple L 1 ν ℝ), norm_zero (E := WallProfile L ν),
    norm_zero (E := ℝ), max_self, max_self, max_eq_left (norm_nonneg m)]

private theorem stokesPullCod_mk_div_norm (L ν : ℝ) (d : TubePres L 1 ν) :
    ‖(⟨0, d, 0, 0⟩ : StokesPullCod L ν)‖ = ‖d‖ := by
  change max ‖(0 : TubeJetTuple L 0 ν Cartesian)‖ (max ‖d‖
    (max ‖(0 : WallProfile L ν)‖ ‖(0 : ℝ)‖)) = ‖d‖
  rw [norm_zero (E := TubeJetTuple L 0 ν Cartesian), norm_zero (E := WallProfile L ν),
    norm_zero (E := ℝ), max_self, max_eq_left (norm_nonneg d), max_eq_right (norm_nonneg d)]

private theorem stokesPullCod_mk_wall_norm (L ν : ℝ) (w : WallProfile L ν) :
    ‖(⟨0, 0, w, 0⟩ : StokesPullCod L ν)‖ = ‖w‖ := by
  change max ‖(0 : TubeJetTuple L 0 ν Cartesian)‖ (max ‖(0 : TubeJetTuple L 1 ν ℝ)‖
    (max ‖w‖ ‖(0 : ℝ)‖)) = ‖w‖
  rw [norm_zero (E := TubeJetTuple L 0 ν Cartesian), norm_zero (E := TubeJetTuple L 1 ν ℝ),
    norm_zero (E := ℝ), max_eq_left (norm_nonneg w), max_eq_right (norm_nonneg w),
    max_eq_right (norm_nonneg w)]

private theorem stokesPullCod_mk_ax_norm (L ν : ℝ) (a : ℝ) :
    ‖(⟨0, 0, 0, a⟩ : StokesPullCod L ν)‖ = ‖a‖ := by
  change max ‖(0 : TubeJetTuple L 0 ν Cartesian)‖ (max ‖(0 : TubeJetTuple L 1 ν ℝ)‖
    (max ‖(0 : WallProfile L ν)‖ ‖a‖)) = ‖a‖
  rw [norm_zero (E := TubeJetTuple L 0 ν Cartesian), norm_zero (E := TubeJetTuple L 1 ν ℝ),
    norm_zero (E := WallProfile L ν), max_eq_right (norm_nonneg a), max_eq_right (norm_nonneg a),
    max_eq_right (norm_nonneg a)]

private def lapCompTraceInnerMap (M : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    (Cartesian →L[ℝ] Cartesian) →ₗ[ℝ] Cartesian where
  toFun J := ∑ i : Fin 3, M (J (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

private theorem lapCompTraceInnerMap_bound (M : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (J : Cartesian →L[ℝ] Cartesian) :
    ‖lapCompTraceInnerMap M J‖ ≤ (3 * ‖M‖) * ‖J‖ := by
  dsimp only [lapCompTraceInnerMap]
  refine (norm_sum_le (Finset.univ : Finset (Fin 3))
    (fun i : Fin 3 ↦ M (J (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1))).trans ?_
  have hT (i : Fin 3) :
      ‖M (J (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)‖ ≤ ‖M‖ * ‖J‖ := by
    have hN : ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ = 1 := by simp
    calc
      ‖M (J (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)‖
          ≤ ‖M (J (EuclideanSpace.single i 1))‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ :=
            (M _).le_opNorm _
      _ ≤ (‖M‖ * (‖J‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖)) *
            ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ := by
            gcongr
            exact (M.le_opNorm _).trans (mul_le_mul_of_nonneg_left (J.le_opNorm _) (norm_nonneg M))
      _ = ‖M‖ * ‖J‖ := by rw [hN, mul_one, mul_one]
  calc
    ∑ i : Fin 3, ‖M (J (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)‖
        ≤ ∑ _i : Fin 3, ‖M‖ * ‖J‖ := Finset.sum_le_sum fun i _ ↦ hT i
    _ = 3 * ‖M‖ * ‖J‖ := by simp [mul_assoc]

private def lapCompTraceOp (M : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) :
    (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
  LinearMap.mkContinuous (lapCompTraceInnerMap M) (3 * ‖M‖) (lapCompTraceInnerMap_bound M)

private def lapCompTraceOuterMap :
    (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) →ₗ[ℝ]
      ((Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian) where
  toFun := lapCompTraceOp
  map_add' _ _ := ContinuousLinearMap.ext fun J ↦ by
    simp [lapCompTraceOp, lapCompTraceInnerMap, Finset.sum_add_distrib]
  map_smul' _ _ := ContinuousLinearMap.ext fun J ↦ by
    simp [lapCompTraceOp, lapCompTraceInnerMap, Finset.smul_sum]

private def lapCompTraceCLM : (Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian) →L[ℝ]
    (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
  { toLinearMap := lapCompTraceOuterMap
    cont := AddMonoidHomClass.continuous_of_bound lapCompTraceOuterMap 3 fun M ↦
      LinearMap.mkContinuous_norm_le (lapCompTraceInnerMap M) (by positivity)
        (lapCompTraceInnerMap_bound M) }

private def stokesCompScalarCLM : (Cartesian →L[ℝ] ℝ) →L[ℝ] (Cartesian →L[ℝ] Cartesian) →L[ℝ]
    (Cartesian →L[ℝ] ℝ) :=
  ContinuousLinearMap.compL ℝ Cartesian Cartesian ℝ

private def gradVecCLM : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    ({ toFun := fun φ ↦ WithLp.toLp 2 ![φ (EuclideanSpace.single 0 1),
        φ (EuclideanSpace.single 1 1), φ (EuclideanSpace.single 2 1)]
       map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
       map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp } :
      (Cartesian →L[ℝ] ℝ) →ₗ[ℝ] Cartesian)
    3
    (fun φ ↦ by
      have hN (i : Fin 3) : |φ (EuclideanSpace.single i 1)| ≤ ‖φ‖ := by
        rw [← Real.norm_eq_abs]
        calc
          ‖φ (EuclideanSpace.single i 1)‖ ≤ ‖φ‖ * ‖(EuclideanSpace.single i (1 : ℝ) : Cartesian)‖ :=
              φ.le_opNorm _
          _ = ‖φ‖ := by simp
      rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_three]
      have h0 := sq_le_sq' (by linarith [abs_nonneg (φ (EuclideanSpace.single 0 1)), hN 0]) (hN 0)
      have h1 := sq_le_sq' (by linarith [abs_nonneg (φ (EuclideanSpace.single 1 1)), hN 1]) (hN 1)
      have h2 := sq_le_sq' (by linarith [abs_nonneg (φ (EuclideanSpace.single 2 1)), hN 2]) (hN 2)
      rw [sq_abs] at h0 h1 h2
      change φ (EuclideanSpace.single 0 1) ^ 2 + φ (EuclideanSpace.single 1 1) ^ 2 +
          φ (EuclideanSpace.single 2 1) ^ 2 ≤ (3 * ‖φ‖) ^ 2
      nlinarith [sq_nonneg ‖φ‖])

private def divergenceCLM : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    ({ toFun := divergenceOf
       map_add' := fun A B ↦ by simp [divergenceOf, Finset.sum_add_distrib]
       map_smul' := fun r A ↦ by simp [divergenceOf, Finset.mul_sum] } :
      (Cartesian →L[ℝ] Cartesian) →ₗ[ℝ] ℝ)
    3
    (fun A ↦ by
      unfold divergenceOf
      rw [Real.norm_eq_abs]
      refine (Finset.abs_sum_le_sum_abs (fun i : Fin 3 ↦ A (EuclideanSpace.single i 1) i)
        Finset.univ).trans ?_
      have hT (i : Fin 3) : |A (EuclideanSpace.single i 1) i| ≤ ‖A‖ := by
        have h1 : |A (EuclideanSpace.single i 1) i| ≤ ‖A (EuclideanSpace.single i 1)‖ :=
          (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ i)
        have h2 : ‖A (EuclideanSpace.single i 1)‖ ≤ ‖A‖ := by
          simpa using A.le_opNorm (EuclideanSpace.single i 1)
        exact h1.trans h2
      calc
        ∑ i : Fin 3, |A (EuclideanSpace.single i 1) i| ≤ ∑ _i : Fin 3, ‖A‖ :=
          Finset.sum_le_sum fun i _ ↦ hT i
        _ = 3 * ‖A‖ := by simp)

private def coordCLM (i : Fin 3) : Cartesian →L[ℝ] ℝ :=
  EuclideanSpace.proj i

private def stressMatColCLM (η : ℝ) (k : Fin 3) : (Cartesian →L[ℝ] Cartesian) →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    ({ toFun := fun M ↦ (2 * η) • strain M (EuclideanSpace.single k 1)
       map_add' := fun M₁ M₂ ↦ by
         dsimp only [strain]
         rw [map_add (ContinuousLinearMap.adjoint : (Cartesian →L[ℝ] Cartesian) ≃ₗᵢ[ℝ] _)]
         simp only [add_apply, smul_apply, smul_add]
         abel
       map_smul' := fun r M ↦ by
         dsimp only [strain]
         rw [LinearIsometryEquiv.map_smul, ← smul_add, smul_comm (1 / 2 : ℝ) r]
         simp only [smul_apply, RingHom.id_apply]
         rw [smul_comm (2 * η) r] } :
      (Cartesian →L[ℝ] Cartesian) →ₗ[ℝ] Cartesian)
    (2 * |η| + 1)
    (fun M ↦ by
      have hStrain : ‖strain M‖ ≤ ‖M‖ := by
        dsimp only [strain]
        calc
          ‖((1 / 2 : ℝ) • (M + ContinuousLinearMap.adjoint M))‖
              = |(1 / 2 : ℝ)| * ‖M + ContinuousLinearMap.adjoint M‖ := norm_smul _ _
          _ ≤ (1 / 2 : ℝ) * (‖M‖ + ‖ContinuousLinearMap.adjoint M‖) := by
              rw [abs_of_pos (by norm_num)]; gcongr; exact norm_add_le _ _
          _ = (1 / 2 : ℝ) * (‖M‖ + ‖M‖) := by rw [ContinuousLinearMap.adjoint.norm_map]
          _ = ‖M‖ := by ring
      have hEk : ‖(EuclideanSpace.single k (1 : ℝ) : Cartesian)‖ = 1 := by simp
      calc
        ‖(2 * η) • strain M (EuclideanSpace.single k 1)‖
            = |2 * η| * ‖strain M (EuclideanSpace.single k 1)‖ := norm_smul _ _
        _ ≤ (2 * |η|) * (‖strain M‖ * ‖(EuclideanSpace.single k (1 : ℝ) : Cartesian)‖) := by
            rw [abs_mul, show |(2 : ℝ)| = 2 by norm_num]
            gcongr; exact (strain M).le_opNorm _
        _ ≤ (2 * |η|) * ‖M‖ := by rw [hEk, mul_one]; gcongr
        _ ≤ (2 * |η| + 1) * ‖M‖ := by nlinarith [norm_nonneg M])

private def stressPresColCLM (k : Fin 3) : ℝ →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    ({ toFun := fun q ↦ (-q) • EuclideanSpace.single k (1 : ℝ)
       map_add' := fun q₁ q₂ ↦ by rw [neg_add, add_smul]
       map_smul' := fun r q ↦ by simp only [RingHom.id_apply, smul_eq_mul, neg_mul_eq_mul_neg, mul_smul] } :
      ℝ →ₗ[ℝ] Cartesian)
    1
    (fun q ↦ by
      change ‖(-q) • EuclideanSpace.single k (1 : ℝ)‖ ≤ 1 * ‖q‖
      rw [one_mul, norm_smul, Real.norm_eq_abs, abs_neg,
        show ‖(EuclideanSpace.single k (1 : ℝ) : Cartesian)‖ = 1 by simp,
        mul_one, Real.norm_eq_abs])

private theorem stress_eq_mat_add_pres (η q : ℝ) (M : Cartesian →L[ℝ] Cartesian) (k : Fin 3) :
    stress η q M (EuclideanSpace.single k 1) = stressMatColCLM η k M + stressPresColCLM k q := by
  dsimp only [stress, stressMatColCLM, stressPresColCLM, LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply, neg_smul, add_comm]

private def tubeJet0Const (L ν : ℝ) {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    TubeJetTuple L 0 ν F :=
  ⟨fun j ↦ match j with
    | ⟨0, _⟩ => cylConst ν ((continuousMultilinearCurryFin0 ℝ Cartesian F).symm c),
    ⟨fun j ↦ j.elim0, fun j _ ↦ by fin_cases j; rfl⟩⟩

@[simp] private theorem tubeVal_tubeJet0Const {L ν : ℝ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (x : ↥cylinderClosure) :
    tubeVal (tubeJet0Const L ν c) x = c := rfl

theorem clampedCylPt_mem_cylinderClosure (θ z s : ℝ) :
    WithLp.toLp 2 ![min 1 (max 0 s) * Real.cos θ, min 1 (max 0 s) * Real.sin θ, z] ∈
      cylinderClosure := by
  rw [mem_cylinderClosure_iff]
  have hs0 : 0 ≤ min 1 (max 0 s) := le_min zero_le_one (le_max_left 0 s)
  have hs1 : min 1 (max 0 s) ≤ 1 := min_le_left 1 _
  have hN : ‖(WithLp.toLp 2 ![min 1 (max 0 s) * Real.cos θ,
      min 1 (max 0 s) * Real.sin θ] : Transverse)‖ ≤ 1 := by
    rw [← sq_le_sq₀ (norm_nonneg _) zero_le_one, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    have hEq : (min 1 (max 0 s) * Real.cos θ) ^ 2 + (min 1 (max 0 s) * Real.sin θ) ^ 2 =
        (min 1 (max 0 s)) ^ 2 := by
      linear_combination (min 1 (max 0 s)) ^ 2 * Real.cos_sq_add_sin_sq θ
    change (min 1 (max 0 s) * Real.cos θ) ^ 2 + (min 1 (max 0 s) * Real.sin θ) ^ 2 ≤ 1 ^ 2
    rw [hEq]
    nlinarith
  exact hN

private noncomputable def axialMeanFun {L : ℝ} {ν : ℝ} (hSq : HolderProfile L 1 ν)
    (u : TubeJetTuple L 2 ν Cartesian) : ℝ :=
  ∫ z in (0 : ℝ)..L, ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
    s * liftCircle L hSq z *
      tubeVal u ⟨WithLp.toLp 2 ![min 1 (max 0 s) * Real.cos θ,
        min 1 (max 0 s) * Real.sin θ, z], clampedCylPt_mem_cylinderClosure θ z s⟩ 2

private theorem continuous_axialMeanIntegrand {L : ℝ} {ν : ℝ} (hSq : HolderProfile L 1 ν)
    (u : TubeJetTuple L 2 ν Cartesian) :
    Continuous (fun p : ℝ × ℝ × ℝ ↦
      p.2.2 * liftCircle L hSq p.1 *
        tubeVal u ⟨WithLp.toLp 2 ![min 1 (max 0 p.2.2) * Real.cos p.2.1,
          min 1 (max 0 p.2.2) * Real.sin p.2.1, p.1],
          clampedCylPt_mem_cylinderClosure p.2.1 p.1 p.2.2⟩ 2) := by
  have hS : Continuous (fun p : ℝ × ℝ × ℝ ↦
      (⟨WithLp.toLp 2 ![min 1 (max 0 p.2.2) * Real.cos p.2.1,
        min 1 (max 0 p.2.2) * Real.sin p.2.1, p.1],
        clampedCylPt_mem_cylinderClosure p.2.1 p.1 p.2.2⟩ : ↥cylinderClosure)) := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)) _
    fin_cases i
    · exact ((continuous_const.min (continuous_const.max continuous_snd.snd)).mul
        (Real.continuous_cos.comp continuous_snd.fst))
    · exact ((continuous_const.min (continuous_const.max continuous_snd.snd)).mul
        (Real.continuous_sin.comp continuous_snd.fst))
    · exact continuous_fst
  have hH : Continuous (fun z : ℝ ↦ liftCircle L hSq z) := hSq.property.1.continuous
  have hU : Continuous (fun x : ↥cylinderClosure ↦ tubeVal u x 2) := by
    have hEq : (fun x : ↥cylinderClosure ↦ tubeVal u x 2) =
        fun x ↦ (tubeValueCLM L 2 ν Cartesian u x) 2 := by
      ext x; rw [tubeValueCLM_apply]
    rw [hEq]
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) 2).comp
      (tubeValueCLM L 2 ν Cartesian u).continuous_toFun
  exact (continuous_snd.snd.mul (hH.comp continuous_fst)).mul (hU.comp hS)

private theorem norm_axialMeanFun_le (L : ℝ) [Fact (0 < L)] {ν : ℝ}
    (hSq : HolderProfile L 1 ν) (u : TubeJetTuple L 2 ν Cartesian) :
    ‖axialMeanFun hSq u‖ ≤ 2 * Real.pi * L * ‖hSq‖ * ‖u‖ := by
  have hL : (0 : ℝ) < L := Fact.out
  rw [Real.norm_eq_abs]
  change |axialMeanFun hSq u| ≤ 2 * Real.pi * L * ‖hSq‖ * ‖u‖
  dsimp only [axialMeanFun]
  have hPt (z θ s : ℝ) (hs : s ∈ Icc 0 1) :
      ‖s * liftCircle L hSq z *
        tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2‖ ≤ ‖hSq‖ * ‖u‖ := by
    have hH : |liftCircle L hSq z| ≤ ‖hSq‖ := abs_circleJet_le_norm hSq (Nat.zero_le 1) z
    have hU : |tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2| ≤ ‖u‖ := by
      have h1 : |tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2| ≤
          ‖tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩‖ :=
        (Real.norm_eq_abs _).symm.trans_le (PiLp.norm_apply_le _ 2)
      have h2 : ‖tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩‖ ≤
          ‖u.1 ⟨0, by decide⟩ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩‖ := by
        have hOp := (u.1 ⟨0, by decide⟩ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩).le_opNorm Fin.elim0
        rw [Fin.prod_univ_zero, mul_one] at hOp
        exact hOp
      exact h1.trans (h2.trans (((u.1 ⟨0, by decide⟩).norm_apply_le _).trans
        (norm_le_pi_norm u.1 ⟨0, by decide⟩)))
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs.1]
    calc
      s * |liftCircle L hSq z| * |tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2|
          ≤ 1 * ‖hSq‖ * ‖u‖ := by gcongr; exact hs.2
      _ = ‖hSq‖ * ‖u‖ := by rw [one_mul]
  have hIntS (z θ : ℝ) : ‖∫ s in (0 : ℝ)..1, s * liftCircle L hSq z *
      tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2‖ ≤ ‖hSq‖ * ‖u‖ := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖hSq‖ * ‖u‖)
      fun s hs ↦ ?_).trans (by norm_num)
    rw [uIoc_of_le zero_le_one] at hs
    exact hPt z θ s ⟨hs.1.le, hs.2⟩
  have hIntΘ (z : ℝ) : ‖∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
      s * liftCircle L hSq z *
        tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2‖ ≤
      2 * Real.pi * (‖hSq‖ * ‖u‖) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖hSq‖ * ‖u‖)
      fun θ _ ↦ hIntS z θ).trans_eq ?_
    rw [sub_zero, abs_of_nonneg Real.two_pi_pos.le, mul_comm]
  have hIntZ : ‖∫ z in (0 : ℝ)..L, ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
      s * liftCircle L hSq z *
        tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2‖ ≤
      L * (2 * Real.pi * (‖hSq‖ * ‖u‖)) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := 2 * Real.pi * (‖hSq‖ * ‖u‖)) fun z _ ↦ hIntΘ z).trans_eq ?_
    rw [sub_zero, abs_of_nonneg hL.le, mul_comm]
  rw [← Real.norm_eq_abs]
  exact hIntZ.trans_eq (by ring)

private def axialMeanCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} :
    HolderProfile L 1 ν →L[ℝ] TubeJetTuple L 2 ν Cartesian →L[ℝ] ℝ :=
  have hL : 0 < L := Fact.out
  LinearMap.mkContinuous₂
    ({ toFun := fun hSq ↦
        ({ toFun := axialMeanFun hSq
           map_add' := fun u₁ u₂ ↦ by
             have hC₁ := continuous_axialMeanIntegrand hSq u₁
             have hC₂ := continuous_axialMeanIntegrand hSq u₂
             dsimp only [axialMeanFun]
             have hStep1 : ∀ z, (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
                 s * liftCircle L hSq z *
                   tubeVal (u₁ + u₂) ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) =
                 (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
                   s * liftCircle L hSq z *
                     tubeVal u₁ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) +
                 (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
                   s * liftCircle L hSq z *
                     tubeVal u₂ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) := fun z ↦ by
               have hInner : ∀ θ, (∫ s in (0 : ℝ)..1,
                   s * liftCircle L hSq z *
                     tubeVal (u₁ + u₂) ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) =
                   (∫ s in (0 : ℝ)..1,
                     s * liftCircle L hSq z *
                       tubeVal u₁ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) +
                   (∫ s in (0 : ℝ)..1,
                     s * liftCircle L hSq z *
                       tubeVal u₂ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) := fun θ ↦ by
                 have hA1 : IntervalIntegrable (fun s ↦ s * liftCircle L hSq z *
                     tubeVal u₁ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) volume 0 1 :=
                   (hC₁.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable (μ := volume) 0 1
                 have hA2 : IntervalIntegrable (fun s ↦ s * liftCircle L hSq z *
                     tubeVal u₂ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) volume 0 1 :=
                   (hC₂.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))).intervalIntegrable (μ := volume) 0 1
                 rw [← intervalIntegral.integral_add hA1 hA2]
                 refine intervalIntegral.integral_congr fun s _ ↦ ?_
                 change s * liftCircle L hSq z * (tubeVal u₁ _ 2 + tubeVal u₂ _ 2) = _
                 ring
               simp_rw [hInner]
               have hB1 : IntervalIntegrable (fun θ ↦ ∫ s in (0 : ℝ)..1,
                   s * liftCircle L hSq z *
                     tubeVal u₁ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) volume 0 (2 * Real.pi) :=
                 (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                   (f := fun θ s ↦ s * liftCircle L hSq z *
                     tubeVal u₁ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)
                   (show Continuous (Function.uncurry (fun θ s ↦ s * liftCircle L hSq z *
                     tubeVal u₁ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)) from
                     hC₁.comp (continuous_const.prodMk (Continuous.prodMk continuous_fst continuous_snd)))
                   0 1).intervalIntegrable 0 (2 * Real.pi)
               have hB2 : IntervalIntegrable (fun θ ↦ ∫ s in (0 : ℝ)..1,
                   s * liftCircle L hSq z *
                     tubeVal u₂ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) volume 0 (2 * Real.pi) :=
                 (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                   (f := fun θ s ↦ s * liftCircle L hSq z *
                     tubeVal u₂ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)
                   (show Continuous (Function.uncurry (fun θ s ↦ s * liftCircle L hSq z *
                     tubeVal u₂ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)) from
                     hC₂.comp (continuous_const.prodMk (Continuous.prodMk continuous_fst continuous_snd)))
                   0 1).intervalIntegrable 0 (2 * Real.pi)
               exact intervalIntegral.integral_add hB1 hB2
             simp_rw [hStep1]
             have hZ1 : IntervalIntegrable (fun z ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
                 s * liftCircle L hSq z *
                   tubeVal u₁ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) volume 0 L :=
               (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                 (f := fun z θ ↦ ∫ s in (0 : ℝ)..1, s * liftCircle L hSq z *
                   tubeVal u₁ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)
                 (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                   (f := fun p : ℝ × ℝ ↦ fun s ↦ s * liftCircle L hSq p.1 *
                     tubeVal u₁ ⟨_, clampedCylPt_mem_cylinderClosure p.2 p.1 s⟩ 2)
                   (show Continuous (Function.uncurry (fun p : ℝ × ℝ ↦ fun s ↦ s * liftCircle L hSq p.1 *
                     tubeVal u₁ ⟨_, clampedCylPt_mem_cylinderClosure p.2 p.1 s⟩ 2)) from
                     hC₁.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
                   0 1) 0 (2 * Real.pi)).intervalIntegrable 0 L
             have hZ2 : IntervalIntegrable (fun z ↦ ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
                 s * liftCircle L hSq z *
                   tubeVal u₂ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) volume 0 L :=
               (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                 (f := fun z θ ↦ ∫ s in (0 : ℝ)..1, s * liftCircle L hSq z *
                   tubeVal u₂ ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)
                 (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
                   (f := fun p : ℝ × ℝ ↦ fun s ↦ s * liftCircle L hSq p.1 *
                     tubeVal u₂ ⟨_, clampedCylPt_mem_cylinderClosure p.2 p.1 s⟩ 2)
                   (show Continuous (Function.uncurry (fun p : ℝ × ℝ ↦ fun s ↦ s * liftCircle L hSq p.1 *
                     tubeVal u₂ ⟨_, clampedCylPt_mem_cylinderClosure p.2 p.1 s⟩ 2)) from
                     hC₂.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
                   0 1) 0 (2 * Real.pi)).intervalIntegrable 0 L
             exact intervalIntegral.integral_add hZ1 hZ2
           map_smul' := fun r u ↦ by
             dsimp only [axialMeanFun, RingHom.id_apply]
             have hS1 (z θ s : ℝ) : s * liftCircle L hSq z *
                 tubeVal (r • u) ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2 =
                 r * (s * liftCircle L hSq z *
                   tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) := by
               change s * liftCircle L hSq z * (r * tubeVal u _ 2) = _
               ring
             simp_rw [hS1, intervalIntegral.integral_const_mul, smul_eq_mul] } :
          TubeJetTuple L 2 ν Cartesian →ₗ[ℝ] ℝ)
       map_add' := fun h₁ h₂ ↦ LinearMap.ext fun u ↦ by
         have hC₁ := continuous_axialMeanIntegrand h₁ u
         have hC₂ := continuous_axialMeanIntegrand h₂ u
         change axialMeanFun (h₁ + h₂) u = axialMeanFun h₁ u + axialMeanFun h₂ u
         dsimp only [axialMeanFun]
         have hStep1 (z : ℝ) : (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
             s * liftCircle L (h₁ + h₂) z *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) =
             (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
               s * liftCircle L h₁ z *
                 tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) +
             (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
               s * liftCircle L h₂ z *
                 tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) := by
           have hInner (θ : ℝ) : (∫ s in (0 : ℝ)..1, s * liftCircle L (h₁ + h₂) z *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) =
               (∫ s in (0 : ℝ)..1, s * liftCircle L h₁ z *
                 tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) +
               (∫ s in (0 : ℝ)..1, s * liftCircle L h₂ z *
                 tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) := by
             have hA1 : IntervalIntegrable (fun s ↦ s * liftCircle L h₁ z *
                  tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) volume 0 1 :=
                (hC₁.comp ((continuous_const (y := z)).prodMk
                  ((continuous_const (y := θ)).prodMk continuous_id))).intervalIntegrable 0 1
             have hA2 : IntervalIntegrable (fun s ↦ s * liftCircle L h₂ z *
                  tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) volume 0 1 :=
                (hC₂.comp ((continuous_const (y := z)).prodMk
                  ((continuous_const (y := θ)).prodMk continuous_id))).intervalIntegrable 0 1
             rw [← intervalIntegral.integral_add hA1 hA2]
             refine intervalIntegral.integral_congr fun s _ ↦ ?_
             change s * (liftCircle L h₁ z + liftCircle L h₂ z) * _ = _
             ring
           simp_rw [hInner]
           have hB1 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
             (μ := volume)
             (f := fun θ s ↦ s * liftCircle L h₁ z *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)
             (show Continuous (Function.uncurry (fun θ s ↦ s * liftCircle L h₁ z *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)) from
               hC₁.comp (continuous_const.prodMk (Continuous.prodMk continuous_fst continuous_snd)))
             0 1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
           have hB2 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
             (μ := volume)
             (f := fun θ s ↦ s * liftCircle L h₂ z *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)
             (show Continuous (Function.uncurry (fun θ s ↦ s * liftCircle L h₂ z *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)) from
               hC₂.comp (continuous_const.prodMk (Continuous.prodMk continuous_fst continuous_snd)))
             0 1).intervalIntegrable (μ := volume) 0 (2 * Real.pi)
           exact intervalIntegral.integral_add hB1 hB2
         simp_rw [hStep1]
         have hZ1 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
           (μ := volume)
           (f := fun z θ ↦ ∫ s in (0 : ℝ)..1, s * liftCircle L h₁ z *
             tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)
           (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
             (μ := volume)
             (f := fun p : ℝ × ℝ ↦ fun s ↦ s * liftCircle L h₁ p.1 *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure p.2 p.1 s⟩ 2)
             (show Continuous (Function.uncurry (fun p : ℝ × ℝ ↦ fun s ↦ s * liftCircle L h₁ p.1 *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure p.2 p.1 s⟩ 2)) from
               hC₁.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
             0 1) 0 (2 * Real.pi)).intervalIntegrable (μ := volume) 0 L
         have hZ2 := (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
           (μ := volume)
           (f := fun z θ ↦ ∫ s in (0 : ℝ)..1, s * liftCircle L h₂ z *
             tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2)
           (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
             (μ := volume)
             (f := fun p : ℝ × ℝ ↦ fun s ↦ s * liftCircle L h₂ p.1 *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure p.2 p.1 s⟩ 2)
             (show Continuous (Function.uncurry (fun p : ℝ × ℝ ↦ fun s ↦ s * liftCircle L h₂ p.1 *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure p.2 p.1 s⟩ 2)) from
               hC₂.comp (continuous_fst.fst.prodMk (continuous_fst.snd.prodMk continuous_snd)))
             0 1) 0 (2 * Real.pi)).intervalIntegrable (μ := volume) 0 L
         exact intervalIntegral.integral_add hZ1 hZ2
       map_smul' := fun r hSq ↦ LinearMap.ext fun u ↦ by
         change axialMeanFun (r • hSq) u = r * axialMeanFun hSq u
         dsimp only [axialMeanFun]
         have hS1 (z θ s : ℝ) : s * liftCircle L (r • hSq) z *
             tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2 =
             r * (s * liftCircle L hSq z *
               tubeVal u ⟨_, clampedCylPt_mem_cylinderClosure θ z s⟩ 2) := by
           change s * (r * liftCircle L hSq z) * _ = _
           ring
         simp_rw [hS1, intervalIntegral.integral_const_mul] } :
      HolderProfile L 1 ν →ₗ[ℝ] TubeJetTuple L 2 ν Cartesian →ₗ[ℝ] ℝ)
    (2 * Real.pi * L)
    (norm_axialMeanFun_le L)

private theorem norm_axialMeanCLM_apply_le (L : ℝ) [Fact (0 < L)] {ν : ℝ}
    (hSq : HolderProfile L 1 ν) (u : TubeJetTuple L 2 ν Cartesian) :
    ‖axialMeanCLM L (ν := ν) hSq u‖ ≤ 2 * Real.pi * L * ‖hSq‖ * ‖u‖ :=
  norm_axialMeanFun_le L hSq u

/-- Coefficient tuple `(1/h, -h'/h², 1/N, h', h²)` in `(HolderProfile L 1 ν)^5`. -/
abbrev PullCoeff (L ν : ℝ) :=
  HolderProfile L 1 ν × HolderProfile L 1 ν × HolderProfile L 1 ν ×
    HolderProfile L 1 ν × HolderProfile L 1 ν

private theorem dense_cylinderTube_pt (x : ↥cylinderClosure) :
    ∃ seq : ℕ → Cartesian, (∀ n, seq n ∈ cylinderTube) ∧ Tendsto seq atTop (𝓝 x.1) := by
  let t (n : ℕ) : ℝ := 1 - 1 / ((n : ℝ) + 2)
  let seq (n : ℕ) : Cartesian := WithLp.toLp 2 ![t n * x.1 0, t n * x.1 1, x.1 2]
  refine ⟨seq, fun n ↦ ?_, ?_⟩
  · have ht0 : 0 ≤ t n := by
      dsimp only [t]; rw [sub_nonneg, div_le_one (by positivity)]; linarith
    have ht1 : t n < 1 := by
      dsimp only [t]; rw [sub_lt_self_iff]; positivity
    have hx := (mem_cylinderClosure_iff x.1).mp x.2
    change ‖(WithLp.toLp 2 ![t n * x.1 0, t n * x.1 1] : Transverse)‖ < 1
    have hEq : (WithLp.toLp 2 ![t n * x.1 0, t n * x.1 1] : Transverse) =
        t n • (WithLp.toLp 2 ![x.1 0, x.1 1] : Transverse) := by ext i; fin_cases i <;> simp
    rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact (mul_le_of_le_one_right ht0 hx).trans_lt ht1
  · have htLim : Tendsto t atTop (𝓝 (1 : ℝ)) := by
      simpa [t, add_assoc, one_add_one_eq_two] using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1))
    have hPi : Tendsto (fun n ↦ ![t n * x.1 0, t n * x.1 1, x.1 2]) atTop
        (𝓝 ![x.1 0, x.1 1, x.1 2]) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · simpa using htLim.mul_const (x.1 0)
      · simpa using htLim.mul_const (x.1 1)
      · exact tendsto_const_nhds
    have hToLp : (WithLp.toLp 2 ![x.1 0, x.1 1, x.1 2] : Cartesian) = x.1 := by
      ext i; fin_cases i <;> rfl
    rw [← hToLp]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto.comp hPi

private def rotateCylLin (θ : ℝ) : Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    ({ toFun := rotateCartesian θ
       map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [rotateCartesian] <;> ring
       map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [rotateCartesian] <;> ring } :
      Cartesian →ₗ[ℝ] Cartesian)
    1
    (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      rw [show ({ toFun := rotateCartesian θ, map_add' := _, map_smul' := _ } :
            Cartesian →ₗ[ℝ] Cartesian) x = rotateCartesian θ x from rfl]
      have hEq : (rotateCartesian θ x) 0 ^ 2 + (rotateCartesian θ x) 1 ^ 2 + (rotateCartesian θ x) 2 ^ 2 =
          x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        change (Real.cos θ * x 0 - Real.sin θ * x 1) ^ 2 +
            (Real.sin θ * x 0 + Real.cos θ * x 1) ^ 2 + x 2 ^ 2 =
          x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
        linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ
      exact hEq.le)

private def reflectCylLin : Cartesian →L[ℝ] Cartesian :=
  LinearMap.mkContinuous
    ({ toFun := fun x ↦ WithLp.toLp 2 ![x 0, -x 1, x 2]
       map_add' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp [add_comm]
       map_smul' := fun _ _ ↦ PiLp.ext fun i ↦ by fin_cases i <;> simp } :
      Cartesian →ₗ[ℝ] Cartesian)
    1
    (fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
      simp)

private theorem rotateCylLin_comp_neg (θ : ℝ) :
    (rotateCylLin θ).comp (rotateCylLin (-θ)) = ContinuousLinearMap.id ℝ Cartesian := by
  refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
  fin_cases i
  · change Real.cos θ * (Real.cos (-θ) * x 0 - Real.sin (-θ) * x 1) -
        Real.sin θ * (Real.sin (-θ) * x 0 + Real.cos (-θ) * x 1) = x 0
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination x 0 * Real.cos_sq_add_sin_sq θ
  · change Real.sin θ * (Real.cos (-θ) * x 0 - Real.sin (-θ) * x 1) +
        Real.cos θ * (Real.sin (-θ) * x 0 + Real.cos (-θ) * x 1) = x 1
    rw [Real.cos_neg, Real.sin_neg]
    linear_combination x 1 * Real.cos_sq_add_sin_sq θ
  · rfl

private theorem reflectCylLin_comp_self :
    reflectCylLin.comp reflectCylLin = ContinuousLinearMap.id ℝ Cartesian := by
  refine ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [reflectCylLin]

private theorem tubeFDerivCLM_equivariant {L ν : ℝ} {k : ℕ} {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (T : Cartesian →L[ℝ] Cartesian)
    (hT_tube : ∀ x ∈ cylinderTube, T x ∈ cylinderTube)
    (hT_cl : ∀ x ∈ cylinderClosure, T x ∈ cylinderClosure)
    (LF : F →L[ℝ] F) (u : TubeJetTuple L (k + 1) ν F)
    (hEq : ∀ x : ↥cylinderClosure, tubeVal u ⟨T x.1, hT_cl x.1 x.2⟩ = LF (tubeVal u x))
    (x : ↥cylinderClosure) (v : Cartesian) :
    tubeFDerivCLM L k ν F u ⟨T x.1, hT_cl x.1 x.2⟩ (T v) =
      LF (tubeFDerivCLM L k ν F u x v) := by
  have hOnTube (y : Cartesian) (hy : y ∈ cylinderTube) :
      tubeFDerivCLM L k ν F u ⟨T y, hT_cl y (subset_cylinderClosure_of_mem_tube hy)⟩ (T v) =
        LF (tubeFDerivCLM L k ν F u ⟨y, subset_cylinderClosure_of_mem_tube hy⟩ v) := by
    have hU := u.2.1 ⟨0, Nat.zero_lt_succ k⟩ y hy
    have hUT := u.2.1 ⟨0, Nat.zero_lt_succ k⟩ (T y) (hT_tube y hy)
    have hV1 : HasFDerivAt (tubeValueCLM L (k + 1) ν F u).toCartesian
        (tubeFDerivCLM L k ν F u ⟨y, subset_cylinderClosure_of_mem_tube hy⟩) y := by
      have hEq1 : (tubeValueCLM L (k + 1) ν F u).toCartesian =ᶠ[𝓝 y]
          (continuousMultilinearCurryFin0 ℝ Cartesian F) ∘
            (u.1 (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc).toCartesian := by
        filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
        rw [Function.comp_apply,
          CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hz),
          CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hz),
          tubeValueCLM_apply, continuousMultilinearCurryFin0_apply, tubeVal]
        exact congrArg _ (Subsingleton.elim _ _)
      refine (((continuousMultilinearCurryFin0 ℝ Cartesian F).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
        y hU).congr_of_eventuallyEq hEq1).congr_fderiv ?_
      ext w
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin0_apply,
        CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy),
        continuousMultilinearCurryLeftEquiv_apply, tubeFDerivCLM_apply]
      congr 1; ext i; fin_cases i; rfl
    have hV2 : HasFDerivAt (tubeValueCLM L (k + 1) ν F u).toCartesian
        (tubeFDerivCLM L k ν F u ⟨T y, hT_cl y (subset_cylinderClosure_of_mem_tube hy)⟩) (T y) := by
      have hEq2 : (tubeValueCLM L (k + 1) ν F u).toCartesian =ᶠ[𝓝 (T y)]
          (continuousMultilinearCurryFin0 ℝ Cartesian F) ∘
            (u.1 (⟨0, Nat.zero_lt_succ k⟩ : Fin (k + 1)).castSucc).toCartesian := by
        filter_upwards [isOpen_cylinderTube.mem_nhds (hT_tube y hy)] with z hz
        rw [Function.comp_apply,
          CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hz),
          CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hz),
          tubeValueCLM_apply, continuousMultilinearCurryFin0_apply, tubeVal]
        exact congrArg _ (Subsingleton.elim _ _)
      refine (((continuousMultilinearCurryFin0 ℝ Cartesian F).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
        (T y) hUT).congr_of_eventuallyEq hEq2).congr_fderiv ?_
      ext w
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin0_apply,
        CylinderHolder.toCartesian_apply_mem _ (hT_cl y (subset_cylinderClosure_of_mem_tube hy)),
        continuousMultilinearCurryLeftEquiv_apply, tubeFDerivCLM_apply]
      congr 1; ext i; fin_cases i; rfl
    have hLhs := hV2.comp y T.hasFDerivAt
    have hRhs := LF.hasFDerivAt.comp y hV1
    have hEvEq : (tubeValueCLM L (k + 1) ν F u).toCartesian ∘ T =ᶠ[𝓝 y]
        LF ∘ (tubeValueCLM L (k + 1) ν F u).toCartesian := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
      have hzCl := subset_cylinderClosure_of_mem_tube hz
      simp only [Function.comp_apply,
        CylinderHolder.toCartesian_apply_mem _ (hT_cl z hzCl),
        CylinderHolder.toCartesian_apply_mem _ hzCl,
        tubeValueCLM_apply]
      exact hEq ⟨z, hzCl⟩
    have hDer := (hLhs.congr_of_eventuallyEq hEvEq.symm).unique hRhs
    exact ContinuousLinearMap.ext_iff.mp hDer v
  obtain ⟨seq, hseq_tube, hseq_lim⟩ := dense_cylinderTube_pt x
  have hSub : Tendsto (fun n ↦ (⟨seq n, subset_cylinderClosure_of_mem_tube (hseq_tube n)⟩ : ↥cylinderClosure))
      atTop (𝓝 x) := tendsto_subtype_rng.mpr hseq_lim
  have hSubT : Tendsto (fun n ↦ (⟨T (seq n), hT_cl _ (subset_cylinderClosure_of_mem_tube (hseq_tube n))⟩ :
      ↥cylinderClosure)) atTop (𝓝 ⟨T x.1, hT_cl x.1 x.2⟩) :=
    tendsto_subtype_rng.mpr (T.continuous.continuousAt.tendsto.comp hseq_lim)
  have hL : Tendsto (fun n ↦ tubeFDerivCLM L k ν F u
      ⟨T (seq n), hT_cl _ (subset_cylinderClosure_of_mem_tube (hseq_tube n))⟩ (T v)) atTop
      (𝓝 (tubeFDerivCLM L k ν F u ⟨T x.1, hT_cl x.1 x.2⟩ (T v))) :=
    ((ContinuousLinearMap.apply ℝ F (T v)).continuous.comp
      (tubeFDerivCLM L k ν F u).continuous_toFun).continuousAt.tendsto.comp hSubT
  have hR : Tendsto (fun n ↦ LF (tubeFDerivCLM L k ν F u
      ⟨seq n, subset_cylinderClosure_of_mem_tube (hseq_tube n)⟩ v)) atTop
      (𝓝 (LF (tubeFDerivCLM L k ν F u x v))) :=
    (LF.continuous.comp ((ContinuousLinearMap.apply ℝ F v).continuous.comp
      (tubeFDerivCLM L k ν F u).continuous_toFun)).continuousAt.tendsto.comp hSub
  exact tendsto_nhds_unique (hL.congr fun n ↦ hOnTube (seq n) (hseq_tube n)) hR

private theorem rotateTransverse_norm_eq (θ : ℝ) (w : Transverse) :
    ‖rotateTransverse θ w‖ = ‖w‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [rotateTransverse]
  change (Real.cos θ * w 0 - Real.sin θ * w 1) ^ 2 + (Real.sin θ * w 0 + Real.cos θ * w 1) ^ 2 =
    w 0 ^ 2 + w 1 ^ 2
  linear_combination (w 0 ^ 2 + w 1 ^ 2) * Real.cos_sq_add_sin_sq θ

private theorem rotateCylLin_mem_cylinderTube (θ : ℝ) {x : Cartesian} (hx : x ∈ cylinderTube) :
    rotateCylLin θ x ∈ cylinderTube := by
  change ‖rotateTransverse θ (WithLp.toLp 2 ![x 0, x 1])‖ < 1
  rw [rotateTransverse_norm_eq]
  exact hx

private theorem rotateCylLin_mem_cylinderClosure (θ : ℝ) {x : Cartesian} (hx : x ∈ cylinderClosure) :
    rotateCylLin θ x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff] at hx ⊢
  change ‖rotateTransverse θ (WithLp.toLp 2 ![x 0, x 1])‖ ≤ 1
  rw [rotateTransverse_norm_eq]
  exact hx

private theorem reflectCylLin_mem_cylinderTube {x : Cartesian} (hx : x ∈ cylinderTube) :
    reflectCylLin x ∈ cylinderTube := by
  change ‖(WithLp.toLp 2 ![x 0, -x 1] : Transverse)‖ < 1
  have hN : ‖(WithLp.toLp 2 ![x 0, -x 1] : Transverse)‖ = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  rw [hN]; exact hx

private theorem reflectCylLin_mem_cylinderClosure {x : Cartesian} (hx : x ∈ cylinderClosure) :
    reflectCylLin x ∈ cylinderClosure := by
  rw [mem_cylinderClosure_iff] at hx ⊢
  change ‖(WithLp.toLp 2 ![x 0, -x 1] : Transverse)‖ ≤ 1
  have hN : ‖(WithLp.toLp 2 ![x 0, -x 1] : Transverse)‖ = ‖(WithLp.toLp 2 ![x 0, x 1] : Transverse)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp
  rw [hN]; exact hx

private theorem radialDifferential_rotate (a₀ b₀ θ : ℝ) (x v : Cartesian) :
    radialDifferential a₀ b₀ (rotateCylLin θ x) (rotateCylLin θ v) =
      rotateCylLin θ (radialDifferential a₀ b₀ x v) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> (simp [rotateCylLin, rotateCartesian]; try ring)

private theorem radialDifferential_reflect (a₀ b₀ : ℝ) (x v : Cartesian) :
    radialDifferential a₀ b₀ (reflectCylLin x) (reflectCylLin v) =
      reflectCylLin (radialDifferential a₀ b₀ x v) := by
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> (simp [reflectCylLin]; try ring)

private def congrMatCLM (T T_inv : Cartesian →L[ℝ] Cartesian) :
    (Cartesian →L[ℝ] Cartesian) →L[ℝ] (Cartesian →L[ℝ] Cartesian) :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ T.comp (M.comp T_inv)
      map_add' := fun M₁ M₂ ↦ by ext v; simp
      map_smul' := fun r M ↦ by ext v; simp }
    (‖T‖ * ‖T_inv‖)
    (fun M ↦ by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans_eq ?_
      ring)

private theorem rotateCylLin_single0 (θ : ℝ) :
    rotateCylLin θ (EuclideanSpace.single 0 1) =
      Real.cos θ • EuclideanSpace.single 0 1 + Real.sin θ • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [rotateCylLin, rotateCartesian]

private theorem rotateCylLin_single1 (θ : ℝ) :
    rotateCylLin θ (EuclideanSpace.single 1 1) =
      (-Real.sin θ) • EuclideanSpace.single 0 1 + Real.cos θ • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [rotateCylLin, rotateCartesian]

private theorem rotateCylLin_single2 (θ : ℝ) :
    rotateCylLin θ (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [rotateCylLin, rotateCartesian]

private theorem reflectCylLin_single0 :
    reflectCylLin (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 := by
  ext i; fin_cases i <;> simp [reflectCylLin]

private theorem reflectCylLin_single1 :
    reflectCylLin (EuclideanSpace.single 1 1) = -(EuclideanSpace.single 1 1) := by
  ext i; fin_cases i <;> simp [reflectCylLin]

private theorem reflectCylLin_single2 :
    reflectCylLin (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 := by
  ext i; fin_cases i <;> simp [reflectCylLin]

private theorem lapCompTrace_rotate (θ : ℝ) (M : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (J : Cartesian →L[ℝ] Cartesian) :
    (∑ i : Fin 3, M (J (rotateCylLin θ (EuclideanSpace.single i 1)))
        (rotateCylLin θ (EuclideanSpace.single i 1))) = lapCompTraceCLM M J := by
  change (∑ i : Fin 3, M (J (rotateCylLin θ (EuclideanSpace.single i 1)))
      (rotateCylLin θ (EuclideanSpace.single i 1))) =
    ∑ i : Fin 3, M (J (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, rotateCylLin_single0, rotateCylLin_single1,
    rotateCylLin_single2]
  simp only [map_add, map_smul, FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply]
  ext k
  have hC := Real.cos_sq_add_sin_sq θ
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  calc
    _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
            M (J (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) k +
          (Real.cos θ ^ 2 + Real.sin θ ^ 2) *
            M (J (EuclideanSpace.single 1 1)) (EuclideanSpace.single 1 1) k +
          M (J (EuclideanSpace.single 2 1)) (EuclideanSpace.single 2 1) k := by ring
    _ = M (J (EuclideanSpace.single 0 1)) (EuclideanSpace.single 0 1) k +
          M (J (EuclideanSpace.single 1 1)) (EuclideanSpace.single 1 1) k +
          M (J (EuclideanSpace.single 2 1)) (EuclideanSpace.single 2 1) k := by
        rw [hC, one_mul, one_mul]

private theorem lapCompTrace_reflect (M : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (J : Cartesian →L[ℝ] Cartesian) :
    (∑ i : Fin 3, M (J (reflectCylLin (EuclideanSpace.single i 1)))
        (reflectCylLin (EuclideanSpace.single i 1))) = lapCompTraceCLM M J := by
  change (∑ i : Fin 3, M (J (reflectCylLin (EuclideanSpace.single i 1)))
      (reflectCylLin (EuclideanSpace.single i 1))) =
    ∑ i : Fin 3, M (J (EuclideanSpace.single i 1)) (EuclideanSpace.single i 1)
  rw [Fin.sum_univ_three, Fin.sum_univ_three, reflectCylLin_single0, reflectCylLin_single1,
    reflectCylLin_single2]
  simp

private theorem divergenceCLM_congr_rotate (θ : ℝ) (M : Cartesian →L[ℝ] Cartesian) :
    divergenceCLM (congrMatCLM (rotateCylLin θ) (rotateCylLin (-θ)) M) = divergenceCLM M := by
  dsimp only [divergenceCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.mkContinuous_apply, congrMatCLM, divergenceOf]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  have hS0 : rotateCylLin (-θ) (EuclideanSpace.single 0 1) =
      Real.cos θ • EuclideanSpace.single 0 1 - Real.sin θ • EuclideanSpace.single 1 1 := by
    rw [rotateCylLin_single0, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]
  have hS1 : rotateCylLin (-θ) (EuclideanSpace.single 1 1) =
      Real.sin θ • EuclideanSpace.single 0 1 + Real.cos θ • EuclideanSpace.single 1 1 := by
    rw [rotateCylLin_single1, Real.cos_neg, Real.sin_neg, neg_neg]
  have hS2 : rotateCylLin (-θ) (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 :=
    rotateCylLin_single2 (-θ)
  simp only [ContinuousLinearMap.comp_apply]
  rw [hS0, hS1, hS2]
  simp only [map_add, map_sub, map_smul, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
    smul_eq_mul, rotateCylLin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mkContinuous_apply,
    rotateCartesian, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  linear_combination ((M (EuclideanSpace.single 0 1)) 0 + (M (EuclideanSpace.single 1 1)) 1) *
    Real.cos_sq_add_sin_sq θ

private theorem divergenceCLM_congr_reflect (M : Cartesian →L[ℝ] Cartesian) :
    divergenceCLM (congrMatCLM reflectCylLin reflectCylLin M) = divergenceCLM M := by
  dsimp only [divergenceCLM, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.mkContinuous_apply, congrMatCLM, divergenceOf]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [ContinuousLinearMap.comp_apply]
  rw [reflectCylLin_single0, reflectCylLin_single1, reflectCylLin_single2]
  simp [reflectCylLin]

private theorem gradVecCLM_comp_rotate (θ : ℝ) (φ : Cartesian →L[ℝ] ℝ) :
    gradVecCLM (φ.comp (rotateCylLin (-θ))) = rotateCylLin θ (gradVecCLM φ) := by
  have hS0 : rotateCylLin (-θ) (EuclideanSpace.single 0 1) =
      Real.cos θ • EuclideanSpace.single 0 1 - Real.sin θ • EuclideanSpace.single 1 1 := by
    rw [rotateCylLin_single0, Real.cos_neg, Real.sin_neg, neg_smul, sub_eq_add_neg]
  have hS1 : rotateCylLin (-θ) (EuclideanSpace.single 1 1) =
      Real.sin θ • EuclideanSpace.single 0 1 + Real.cos θ • EuclideanSpace.single 1 1 := by
    rw [rotateCylLin_single1, Real.cos_neg, Real.sin_neg, neg_neg]
  have hS2 : rotateCylLin (-θ) (EuclideanSpace.single 2 1) = EuclideanSpace.single 2 1 :=
    rotateCylLin_single2 (-θ)
  dsimp only [gradVecCLM, ContinuousLinearMap.coe_mk', LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, hS0, hS1, hS2]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> (simp [rotateCylLin, rotateCartesian]; try ring)

private theorem gradVecCLM_comp_reflect (φ : Cartesian →L[ℝ] ℝ) :
    gradVecCLM (φ.comp reflectCylLin) = reflectCylLin (gradVecCLM φ) := by
  dsimp only [gradVecCLM, ContinuousLinearMap.coe_mk', LinearMap.mkContinuous_apply,
    LinearMap.coe_mk, AddHom.coe_mk]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, reflectCylLin_single0, reflectCylLin_single1,
    reflectCylLin_single2]
  refine PiLp.ext fun i ↦ ?_
  fin_cases i <;> simp [reflectCylLin]

/-- Rotation- and reflection-equivariant Jacobian tuple `TubeJetTuple L 1 ν (Cartesian →L[ℝ] Cartesian)`. -/
@[ext] structure EquivJac (L ν : ℝ) where
  val : TubeJetTuple L 1 ν (Cartesian →L[ℝ] Cartesian)
  rot : ∀ θ (y : ↥cylinderClosure) (v : Cartesian),
    tubeVal val ⟨rotateCylLin θ y.1, rotateCylLin_mem_cylinderClosure θ y.2⟩ (rotateCylLin θ v) =
      rotateCylLin θ (tubeVal val y v)
  ref : ∀ (y : ↥cylinderClosure) (v : Cartesian),
    tubeVal val ⟨reflectCylLin y.1, reflectCylLin_mem_cylinderClosure y.2⟩ (reflectCylLin v) =
      reflectCylLin (tubeVal val y v)

noncomputable instance (L ν : ℝ) : Add (EquivJac L ν) where
  add J₁ J₂ := ⟨J₁.val + J₂.val,
    fun θ y v ↦ by
      change tubeVal J₁.val ⟨rotateCylLin θ y.1, _⟩ (rotateCylLin θ v) +
          tubeVal J₂.val ⟨rotateCylLin θ y.1, _⟩ (rotateCylLin θ v) =
        rotateCylLin θ (tubeVal J₁.val y v + tubeVal J₂.val y v)
      rw [J₁.rot θ y v, J₂.rot θ y v, map_add],
    fun y v ↦ by
      change tubeVal J₁.val ⟨reflectCylLin y.1, _⟩ (reflectCylLin v) +
          tubeVal J₂.val ⟨reflectCylLin y.1, _⟩ (reflectCylLin v) =
        reflectCylLin (tubeVal J₁.val y v + tubeVal J₂.val y v)
      rw [J₁.ref y v, J₂.ref y v, map_add]⟩

noncomputable instance (L ν : ℝ) : Zero (EquivJac L ν) where
  zero := ⟨0, fun θ y v ↦ by simp [tubeVal], fun y v ↦ by simp [tubeVal]⟩

noncomputable instance (L ν : ℝ) : Neg (EquivJac L ν) where
  neg J := ⟨-J.val,
    fun θ y v ↦ by
      change -tubeVal J.val ⟨rotateCylLin θ y.1, _⟩ (rotateCylLin θ v) =
        rotateCylLin θ (-tubeVal J.val y v)
      rw [J.rot θ y v, map_neg],
    fun y v ↦ by
      change -tubeVal J.val ⟨reflectCylLin y.1, _⟩ (reflectCylLin v) =
        reflectCylLin (-tubeVal J.val y v)
      rw [J.ref y v, map_neg]⟩

noncomputable instance (L ν : ℝ) : Sub (EquivJac L ν) where
  sub J₁ J₂ := ⟨J₁.val - J₂.val,
    fun θ y v ↦ by
      change tubeVal J₁.val ⟨rotateCylLin θ y.1, _⟩ (rotateCylLin θ v) -
          tubeVal J₂.val ⟨rotateCylLin θ y.1, _⟩ (rotateCylLin θ v) =
        rotateCylLin θ (tubeVal J₁.val y v - tubeVal J₂.val y v)
      rw [J₁.rot θ y v, J₂.rot θ y v, map_sub],
    fun y v ↦ by
      change tubeVal J₁.val ⟨reflectCylLin y.1, _⟩ (reflectCylLin v) -
          tubeVal J₂.val ⟨reflectCylLin y.1, _⟩ (reflectCylLin v) =
        reflectCylLin (tubeVal J₁.val y v - tubeVal J₂.val y v)
      rw [J₁.ref y v, J₂.ref y v, map_sub]⟩

noncomputable instance (L ν : ℝ) : SMul ℝ (EquivJac L ν) where
  smul r J := ⟨r • J.val,
    fun θ y v ↦ by
      change r • tubeVal J.val ⟨rotateCylLin θ y.1, _⟩ (rotateCylLin θ v) =
        rotateCylLin θ (r • tubeVal J.val y v)
      rw [J.rot θ y v, map_smul],
    fun y v ↦ by
      change r • tubeVal J.val ⟨reflectCylLin y.1, _⟩ (reflectCylLin v) =
        reflectCylLin (r • tubeVal J.val y v)
      rw [J.ref y v, map_smul]⟩

noncomputable instance (L ν : ℝ) : AddCommGroup (EquivJac L ν) where
  add_assoc a b c := EquivJac.ext (add_assoc a.val b.val c.val)
  zero_add a := EquivJac.ext (zero_add a.val)
  add_zero a := EquivJac.ext (add_zero a.val)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := EquivJac.ext (neg_add_cancel a.val)
  add_comm a b := EquivJac.ext (add_comm a.val b.val)
  sub_eq_add_neg a b := EquivJac.ext (sub_eq_add_neg a.val b.val)

noncomputable instance (L ν : ℝ) : NormedAddCommGroup (EquivJac L ν) :=
  AddGroupNorm.toNormedAddCommGroup
    { toFun := fun J : EquivJac L ν ↦ ‖J.val‖
      map_zero' := norm_zero (E := TubeJetTuple L 1 ν (Cartesian →L[ℝ] Cartesian))
      add_le' := fun J₁ J₂ ↦ norm_add_le J₁.val J₂.val
      neg' := fun J ↦ norm_neg J.val
      eq_zero_of_map_eq_zero' := fun _ hJ ↦
        EquivJac.ext ((norm_eq_zero (E := TubeJetTuple L 1 ν (Cartesian →L[ℝ] Cartesian))).mp hJ) }

noncomputable instance (L ν : ℝ) : NormedSpace ℝ (EquivJac L ν) where
  one_smul a := EquivJac.ext (one_smul ℝ a.val)
  mul_smul r s a := EquivJac.ext (mul_smul r s a.val)
  smul_zero r := EquivJac.ext (Subtype.ext (funext fun _ ↦ smul_zero r))
  smul_add r a b := EquivJac.ext (smul_add r a.val b.val)
  add_smul r s a := EquivJac.ext (add_smul r s a.val)
  zero_smul a := EquivJac.ext (zero_smul ℝ a.val)
  norm_smul_le r a := norm_smul_le r a.val

private def equivJacConst (L ν : ℝ) : EquivJac L ν where
  val := tubeJet1Const L ν radialBaseLin
  rot θ y v := by
    rw [tubeVal_tubeJet1Const, tubeVal_tubeJet1Const]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [radialBaseLin, rotateCylLin, rotateCartesian]
  ref y v := by
    rw [tubeVal_tubeJet1Const, tubeVal_tubeJet1Const]
    refine PiLp.ext fun i ↦ ?_
    fin_cases i <;> simp [radialBaseLin, reflectCylLin]

private def equivJacAMap (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →ₗ[ℝ] EquivJac L ν where
  toFun a :=
    { val := (tubeJetCompLeftCLM L 1 ν radialALin) (axialLiftTube1CLM L hν₀ hν₁ a)
      rot := fun θ y v ↦ by
        rw [tubeVal_tubeJetCompLeftCLM, tubeVal_tubeJetCompLeftCLM,
          tubeVal_axialLiftTube1CLM, tubeVal_axialLiftTube1CLM]
        change radialALin (liftCircle L a ((rotateCylLin θ y.1) 2)) (rotateCylLin θ v) =
          rotateCylLin θ (radialALin (liftCircle L a (y.1 2)) v)
        have hz : (rotateCylLin θ y.1) 2 = y.1 2 := rfl
        rw [hz]
        refine PiLp.ext fun i ↦ ?_
        fin_cases i <;> simp [radialALin, radialAOp, radialALinMap, rotateCylLin, rotateCartesian] <;> ring
      ref := fun y v ↦ by
        rw [tubeVal_tubeJetCompLeftCLM, tubeVal_tubeJetCompLeftCLM,
          tubeVal_axialLiftTube1CLM, tubeVal_axialLiftTube1CLM]
        change radialALin (liftCircle L a ((reflectCylLin y.1) 2)) (reflectCylLin v) =
          reflectCylLin (radialALin (liftCircle L a (y.1 2)) v)
        have hz : (reflectCylLin y.1) 2 = y.1 2 := rfl
        rw [hz]
        refine PiLp.ext fun i ↦ ?_
        fin_cases i <;> simp [radialALin, radialAOp, radialALinMap, reflectCylLin] }
  map_add' _ _ := EquivJac.ext (map_add ((tubeJetCompLeftCLM L 1 ν radialALin).comp
    (axialLiftTube1CLM L hν₀ hν₁)) _ _)
  map_smul' _ _ := EquivJac.ext (map_smul ((tubeJetCompLeftCLM L 1 ν radialALin).comp
    (axialLiftTube1CLM L hν₀ hν₁)) _ _)

private def equivJacACLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →L[ℝ] EquivJac L ν :=
  { toLinearMap := equivJacAMap L hν₀ hν₁
    cont := AddMonoidHomClass.continuous_of_bound (equivJacAMap L hν₀ hν₁)
      ‖(tubeJetCompLeftCLM L 1 ν radialALin).comp (axialLiftTube1CLM L hν₀ hν₁)‖
      fun a ↦ ((tubeJetCompLeftCLM L 1 ν radialALin).comp (axialLiftTube1CLM L hν₀ hν₁)).le_opNorm a }

private def equivJacBMap (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →ₗ[ℝ] EquivJac L ν where
  toFun b :=
    { val := invJacBCLM L hν₀ hν₁ b
      rot := fun θ y v ↦ by
        have h0 : invJacTube L hν₀ hν₁ 0 b =
            tubeJet1Const L ν radialBaseLin + invJacBCLM L hν₀ hν₁ b := by
          dsimp only [invJacTube]
          rw [map_zero, add_zero]
        have hVal (z : ↥cylinderClosure) (w : Cartesian) :
            tubeVal (invJacBCLM L hν₀ hν₁ b) z w =
              radialDifferential 0 (liftCircle L b (z.1 2)) z.1 w - radialBaseLin w := by
          have hz := congrArg (fun f : Cartesian →L[ℝ] Cartesian ↦ f w)
            (tubeVal_invJacTube hν₀ hν₁ 0 b z)
          rw [h0] at hz
          change tubeVal (tubeJet1Const L ν radialBaseLin) z w +
            tubeVal (invJacBCLM L hν₀ hν₁ b) z w = _ at hz
          rw [tubeVal_tubeJet1Const] at hz
          change radialBaseLin w + tubeVal (invJacBCLM L hν₀ hν₁ b) z w =
            radialDifferential (liftCircle L (0 : HolderProfile L 1 ν) (z.1 2))
              (liftCircle L b (z.1 2)) z.1 w at hz
          have hZero : liftCircle L (0 : HolderProfile L 1 ν) (z.1 2) = 0 := rfl
          rw [hZero] at hz
          exact eq_sub_of_add_eq' hz
        have hBase : radialBaseLin (rotateCylLin θ v) = rotateCylLin θ (radialBaseLin v) :=
          PiLp.ext fun i ↦ by fin_cases i <;> simp [radialBaseLin, rotateCylLin, rotateCartesian]
        rw [hVal, hVal]
        have hz2 : (rotateCylLin θ y.1) 2 = y.1 2 := rfl
        rw [hz2, radialDifferential_rotate, hBase, map_sub]
      ref := fun y v ↦ by
        have h0 : invJacTube L hν₀ hν₁ 0 b =
            tubeJet1Const L ν radialBaseLin + invJacBCLM L hν₀ hν₁ b := by
          dsimp only [invJacTube]
          rw [map_zero, add_zero]
        have hVal (z : ↥cylinderClosure) (w : Cartesian) :
            tubeVal (invJacBCLM L hν₀ hν₁ b) z w =
              radialDifferential 0 (liftCircle L b (z.1 2)) z.1 w - radialBaseLin w := by
          have hz := congrArg (fun f : Cartesian →L[ℝ] Cartesian ↦ f w)
            (tubeVal_invJacTube hν₀ hν₁ 0 b z)
          rw [h0] at hz
          change tubeVal (tubeJet1Const L ν radialBaseLin) z w +
            tubeVal (invJacBCLM L hν₀ hν₁ b) z w = _ at hz
          rw [tubeVal_tubeJet1Const] at hz
          change radialBaseLin w + tubeVal (invJacBCLM L hν₀ hν₁ b) z w =
            radialDifferential (liftCircle L (0 : HolderProfile L 1 ν) (z.1 2))
              (liftCircle L b (z.1 2)) z.1 w at hz
          have hZero : liftCircle L (0 : HolderProfile L 1 ν) (z.1 2) = 0 := rfl
          rw [hZero] at hz
          exact eq_sub_of_add_eq' hz
        have hBase : radialBaseLin (reflectCylLin v) = reflectCylLin (radialBaseLin v) :=
          PiLp.ext fun i ↦ by fin_cases i <;> simp [radialBaseLin, reflectCylLin]
        rw [hVal, hVal]
        have hz2 : (reflectCylLin y.1) 2 = y.1 2 := rfl
        rw [hz2, radialDifferential_reflect, hBase, map_sub]
    }
  map_add' _ _ := EquivJac.ext (map_add (invJacBCLM L hν₀ hν₁) _ _)
  map_smul' _ _ := EquivJac.ext (map_smul (invJacBCLM L hν₀ hν₁) _ _)

private def equivJacBCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    HolderProfile L 1 ν →L[ℝ] EquivJac L ν :=
  { toLinearMap := equivJacBMap L hν₀ hν₁
    cont := AddMonoidHomClass.continuous_of_bound (equivJacBMap L hν₀ hν₁)
      ‖invJacBCLM L hν₀ hν₁‖ fun b ↦ (invJacBCLM L hν₀ hν₁).le_opNorm b }

private def equivJacOfProfiles (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (a b : HolderProfile L 1 ν) : EquivJac L ν :=
  equivJacConst L ν + equivJacACLM L hν₀ hν₁ a + equivJacBCLM L hν₀ hν₁ b

private theorem equivJacOfProfiles_val (L : ℝ) [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (a b : HolderProfile L 1 ν) :
    (equivJacOfProfiles L hν₀ hν₁ a b).val = invJacTube L hν₀ hν₁ a b := rfl

private theorem analyticOnNhd_equivJacOfProfiles (L : ℝ) [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) :
    AnalyticOnNhd ℝ (fun ab : HolderProfile L 1 ν × HolderProfile L 1 ν ↦
      equivJacOfProfiles L hν₀ hν₁ ab.1 ab.2) univ := fun _ _ ↦
  (analyticAt_const.add ((equivJacACLM L hν₀ hν₁).analyticAt _ |>.comp analyticAt_fst)).add
    ((equivJacBCLM L hν₀ hν₁).analyticAt _ |>.comp analyticAt_snd)

private def gradUTerm (L ν : ℝ) (J : EquivJac L ν) (x : StokesPullDom L ν) :
    TubeJetTuple L 1 ν (Cartesian →L[ℝ] Cartesian) :=
  tubeJet1BilinCLM L ν (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
    (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM (tubeDerivCLM L 1 ν Cartesian x.u.1) J.val

private theorem gradUTerm_norm_le (L ν : ℝ) (J : EquivJac L ν) (x : StokesPullDom L ν) :
    ‖gradUTerm L ν J x‖ ≤
      tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
        (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
        ‖tubeDerivCLM L 1 ν Cartesian‖ * ‖J‖ * ‖x‖ := by
  have hx : ‖x.u.1‖ ≤ ‖x‖ := le_max_left ‖x.u‖ (max ‖x.p‖ ‖x.ell‖)
  calc
    ‖gradUTerm L ν J x‖
        ≤ tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
            (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
            ‖tubeDerivCLM L 1 ν Cartesian x.u.1‖ * ‖J.val‖ :=
          norm_tubeJet1BilinCLM_le (A := Cartesian →L[ℝ] Cartesian)
            (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM _ _
    _ ≤ tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
            (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
          (‖tubeDerivCLM L 1 ν Cartesian‖ * ‖x.u.1‖) * ‖J‖ := by
        have hB : 0 ≤ tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
            (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM := by
          dsimp only [tubeJet1BilinBound]; positivity
        gcongr
        · exact (tubeDerivCLM L 1 ν Cartesian).le_opNorm x.u.1
        · exact (le_rfl : ‖J.val‖ ≤ ‖J‖)
    _ ≤ tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
            (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
          (‖tubeDerivCLM L 1 ν Cartesian‖ * ‖x‖) * ‖J‖ := by
        have hB : 0 ≤ tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
            (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM := by
          dsimp only [tubeJet1BilinBound]; positivity
        gcongr
    _ = _ := by ring

private theorem symmT_gradU (L ν : ℝ) (J₁ J₂ : EquivJac L ν) (x : StokesPullDom L ν)
    (T T_inv : Cartesian →L[ℝ] Cartesian)
    (hT_tube : ∀ y ∈ cylinderTube, T y ∈ cylinderTube)
    (hT_cl : ∀ y ∈ cylinderClosure, T y ∈ cylinderClosure)
    (hT_inv : T.comp T_inv = ContinuousLinearMap.id ℝ Cartesian)
    (hT_inv' : T_inv.comp T = ContinuousLinearMap.id ℝ Cartesian)
    (hJ₁ : ∀ (y : ↥cylinderClosure) (v : Cartesian),
      tubeVal J₁.val ⟨T y.1, hT_cl y.1 y.2⟩ (T v) = T (tubeVal J₁.val y v))
    (hJ₂ : ∀ (y : ↥cylinderClosure) (v : Cartesian),
      tubeVal J₂.val ⟨T y.1, hT_cl y.1 y.2⟩ (T v) = T (tubeVal J₂.val y v))
    (hU_eq : ∀ y : ↥cylinderClosure, tubeVal x.u.1 ⟨T y.1, hT_cl y.1 y.2⟩ = T (tubeVal x.u.1 y))
    (hP_eq : ∀ y : ↥cylinderClosure, tubeVal x.p.1 ⟨T y.1, hT_cl y.1 y.2⟩ = tubeVal x.p.1 y) :
    (∀ y : ↥cylinderClosure,
      tubeVal (gradUTerm L ν J₁ x) ⟨T y.1, hT_cl y.1 y.2⟩ =
        congrMatCLM T T_inv (tubeVal (gradUTerm L ν J₁ x) y)) ∧
    (∀ y : ↥cylinderClosure, ∀ v w : Cartesian,
      (tubeFDerivCLM L 0 ν _ (gradUTerm L ν J₁ x) ⟨T y.1, hT_cl y.1 y.2⟩
          (tubeVal J₂.val ⟨T y.1, hT_cl y.1 y.2⟩ (T v))) (T w) =
        T ((tubeFDerivCLM L 0 ν _ (gradUTerm L ν J₁ x) y (tubeVal J₂.val y v)) w)) ∧
    (∀ y : ↥cylinderClosure, ∀ v : Cartesian,
      tubeFDerivCLM L 0 ν ℝ x.p.1 ⟨T y.1, hT_cl y.1 y.2⟩ (T v) =
        tubeFDerivCLM L 0 ν ℝ x.p.1 y v) := by
  have hDu (y : ↥cylinderClosure) (v : Cartesian) :
      tubeFDerivCLM L 1 ν Cartesian x.u.1 ⟨T y.1, hT_cl y.1 y.2⟩ (T v) =
        T (tubeFDerivCLM L 1 ν Cartesian x.u.1 y v) :=
    tubeFDerivCLM_equivariant T hT_tube hT_cl T x.u.1 hU_eq y v
  have hT_inv_apply (v : Cartesian) : T (T_inv v) = v :=
    ContinuousLinearMap.ext_iff.mp hT_inv v
  have hGradU (y : ↥cylinderClosure) :
      tubeVal (gradUTerm L ν J₁ x) ⟨T y.1, hT_cl y.1 y.2⟩ =
        congrMatCLM T T_inv (tubeVal (gradUTerm L ν J₁ x) y) := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    have hv : v = T (T_inv v) := (hT_inv_apply v).symm
    calc
      tubeVal (gradUTerm L ν J₁ x) ⟨T y.1, hT_cl y.1 y.2⟩ v
          = tubeVal (gradUTerm L ν J₁ x) ⟨T y.1, hT_cl y.1 y.2⟩ (T (T_inv v)) := by rw [← hv]
      _ = tubeFDerivCLM L 1 ν Cartesian x.u.1 ⟨T y.1, hT_cl y.1 y.2⟩
            (tubeVal J₁.val ⟨T y.1, hT_cl y.1 y.2⟩ (T (T_inv v))) := by
          dsimp only [gradUTerm]; rw [tubeVal_tubeJet1BilinCLM]; rfl
      _ = T (tubeFDerivCLM L 1 ν Cartesian x.u.1 y (tubeVal J₁.val y (T_inv v))) := by
          rw [hJ₁ y (T_inv v), hDu]
      _ = congrMatCLM T T_inv (tubeVal (gradUTerm L ν J₁ x) y) v := by
          dsimp only [gradUTerm, congrMatCLM]; rw [tubeVal_tubeJet1BilinCLM]; rfl
  have hDGradU (y : ↥cylinderClosure) (v : Cartesian) :
      tubeFDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ x)
          ⟨T y.1, hT_cl y.1 y.2⟩ (T v) =
        congrMatCLM T T_inv
          (tubeFDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ x) y v) :=
    tubeFDerivCLM_equivariant T hT_tube hT_cl (congrMatCLM T T_inv) (gradUTerm L ν J₁ x) hGradU y v
  have hHess (y : ↥cylinderClosure) (v w : Cartesian) :
      (tubeFDerivCLM L 0 ν _ (gradUTerm L ν J₁ x) ⟨T y.1, hT_cl y.1 y.2⟩
          (tubeVal J₂.val ⟨T y.1, hT_cl y.1 y.2⟩ (T v))) (T w) =
        T ((tubeFDerivCLM L 0 ν _ (gradUTerm L ν J₁ x) y (tubeVal J₂.val y v)) w) := by
    rw [hJ₂ y v, hDGradU y (tubeVal J₂.val y v)]
    change T ((tubeFDerivCLM L 0 ν _ (gradUTerm L ν J₁ x) y (tubeVal J₂.val y v)) (T_inv (T w))) = _
    have hInv2 : T_inv (T w) = w := ContinuousLinearMap.ext_iff.mp hT_inv' w
    rw [hInv2]
  have hDp (y : ↥cylinderClosure) (v : Cartesian) :
      tubeFDerivCLM L 0 ν ℝ x.p.1 ⟨T y.1, hT_cl y.1 y.2⟩ (T v) =
        tubeFDerivCLM L 0 ν ℝ x.p.1 y v :=
    tubeFDerivCLM_equivariant T hT_tube hT_cl (ContinuousLinearMap.id ℝ ℝ) x.p.1 hP_eq y v
  exact ⟨hGradU, hHess, hDp⟩

private def lapUTuple (L ν : ℝ) (J₁ J₂ : EquivJac L ν) (x : StokesPullDom L ν) :
    TubeJetTuple L 0 ν Cartesian :=
  tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM
    (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ x))
    (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J₂.val)

private theorem lapUTuple_symm (L ν : ℝ) (J₁ J₂ : EquivJac L ν) (x : StokesPullDom L ν)
    (T T_inv : Cartesian →L[ℝ] Cartesian)
    (hT_tube : ∀ y ∈ cylinderTube, T y ∈ cylinderTube)
    (hT_cl : ∀ y ∈ cylinderClosure, T y ∈ cylinderClosure)
    (hT_inv : T.comp T_inv = ContinuousLinearMap.id ℝ Cartesian)
    (hT_inv' : T_inv.comp T = ContinuousLinearMap.id ℝ Cartesian)
    (hJ₁ : ∀ (y : ↥cylinderClosure) (v : Cartesian),
      tubeVal J₁.val ⟨T y.1, hT_cl y.1 y.2⟩ (T v) = T (tubeVal J₁.val y v))
    (hJ₂ : ∀ (y : ↥cylinderClosure) (v : Cartesian),
      tubeVal J₂.val ⟨T y.1, hT_cl y.1 y.2⟩ (T v) = T (tubeVal J₂.val y v))
    (hU_eq : ∀ y : ↥cylinderClosure, tubeVal x.u.1 ⟨T y.1, hT_cl y.1 y.2⟩ = T (tubeVal x.u.1 y))
    (hP_eq : ∀ y : ↥cylinderClosure, tubeVal x.p.1 ⟨T y.1, hT_cl y.1 y.2⟩ = tubeVal x.p.1 y)
    (hTrace : ∀ M J, (∑ i : Fin 3, M (J (T (EuclideanSpace.single i 1)))
      (T (EuclideanSpace.single i 1))) = lapCompTraceCLM M J)
    (y : ↥cylinderClosure) :
    tubeVal (lapUTuple L ν J₁ J₂ x) ⟨T y.1, hT_cl y.1 y.2⟩ =
      T (tubeVal (lapUTuple L ν J₁ J₂ x) y) := by
  have hSym := symmT_gradU L ν J₁ J₂ x T T_inv hT_tube hT_cl hT_inv hT_inv'
    hJ₁ hJ₂ hU_eq hP_eq
  dsimp only [lapUTuple]
  rw [tubeVal_tubeJet0BilinCLM (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
        (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian),
      tubeVal_tubeJet0BilinCLM (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
        (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian)]
  change lapCompTraceCLM
      (tubeFDerivCLM L 0 ν _ (gradUTerm L ν J₁ x) ⟨T y.1, hT_cl y.1 y.2⟩)
      (tubeVal J₂.val ⟨T y.1, hT_cl y.1 y.2⟩) =
    T (lapCompTraceCLM (tubeFDerivCLM L 0 ν _ (gradUTerm L ν J₁ x) y) (tubeVal J₂.val y))
  rw [← hTrace (tubeFDerivCLM L 0 ν _ (gradUTerm L ν J₁ x) ⟨T y.1, hT_cl y.1 y.2⟩)
    (tubeVal J₂.val ⟨T y.1, hT_cl y.1 y.2⟩)]
  dsimp only [lapCompTraceCLM, lapCompTraceOuterMap, lapCompTraceOp, lapCompTraceInnerMap,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_congr rfl fun i _ ↦
      hSym.2.1 y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1), ← map_sum]
  rfl

private def lapUVal (L ν : ℝ) (J₁ J₂ : EquivJac L ν) (x : StokesPullDom L ν) :
    TubeVel L 0 ν :=
  ⟨lapUTuple L ν J₁ J₂ x, fun y ↦ ⟨fun θ ↦
    lapUTuple_symm L ν J₁ J₂ x (rotateCylLin θ) (rotateCylLin (-θ))
      (fun z hz ↦ rotateCylLin_mem_cylinderTube θ hz)
      (fun z hz ↦ rotateCylLin_mem_cylinderClosure θ hz)
      (rotateCylLin_comp_neg θ) (by simpa using rotateCylLin_comp_neg (-θ))
      (J₁.rot θ) (J₂.rot θ) (fun z ↦ (x.u.2 z).1 θ) (fun z ↦ (x.p.2 z).1 θ)
      (lapCompTrace_rotate θ) y,
    lapUTuple_symm L ν J₁ J₂ x reflectCylLin reflectCylLin
      (fun z hz ↦ reflectCylLin_mem_cylinderTube hz)
      (fun z hz ↦ reflectCylLin_mem_cylinderClosure hz)
      reflectCylLin_comp_self reflectCylLin_comp_self J₁.ref J₂.ref
      (fun z ↦ (x.u.2 z).2) (fun z ↦ (x.p.2 z).2)
      lapCompTrace_reflect y⟩⟩

private def lapUCodBound (L ν : ℝ) : ℝ :=
  tubeJet0BilinBound L ν (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM *
    ‖tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian)‖ *
    tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
    ‖tubeDerivCLM L 1 ν Cartesian‖ *
    ‖tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)‖

private theorem gradUTerm_add_x (L ν : ℝ) (J : EquivJac L ν) (x y : StokesPullDom L ν) :
    gradUTerm L ν J (x + y) = gradUTerm L ν J x + gradUTerm L ν J y := by
  have hu : (x + y).u.1 = x.u.1 + y.u.1 := rfl
  have hD : tubeDerivCLM L 1 ν Cartesian (x + y).u.1 =
      tubeDerivCLM L 1 ν Cartesian x.u.1 + tubeDerivCLM L 1 ν Cartesian y.u.1 :=
    (congrArg (tubeDerivCLM L 1 ν Cartesian) hu).trans
      (ContinuousLinearMap.map_add (tubeDerivCLM L 1 ν Cartesian) x.u.1 y.u.1)
  exact (congrArg (fun z ↦ tubeJet1BilinCLM L ν (A := Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM z J.val) hD).trans
    (tubeJet1BilinCLM_add_left (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM _ _ J.val)

private theorem gradUTerm_smul_x (L ν : ℝ) (J : EquivJac L ν) (r : ℝ) (x : StokesPullDom L ν) :
    gradUTerm L ν J (r • x) = r • gradUTerm L ν J x := by
  have hu : (r • x).u.1 = r • x.u.1 := rfl
  have hD : tubeDerivCLM L 1 ν Cartesian (r • x).u.1 =
      r • tubeDerivCLM L 1 ν Cartesian x.u.1 :=
    (congrArg (tubeDerivCLM L 1 ν Cartesian) hu).trans
      (ContinuousLinearMap.map_smul (tubeDerivCLM L 1 ν Cartesian) r x.u.1)
  exact (congrArg (fun z ↦ tubeJet1BilinCLM L ν (A := Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM z J.val) hD).trans
    (tubeJet1BilinCLM_smul_left (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM r _ J.val)

private theorem gradUTerm_add_J (L ν : ℝ) (A B : EquivJac L ν) (x : StokesPullDom L ν) :
    gradUTerm L ν (A + B) x = gradUTerm L ν A x + gradUTerm L ν B x := by
  have hJ : (A + B).val = A.val + B.val := rfl
  exact (congrArg (tubeJet1BilinCLM L ν (A := Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM
      (tubeDerivCLM L 1 ν Cartesian x.u.1)) hJ).trans
    (tubeJet1BilinCLM_add_right (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM _ A.val B.val)

private theorem gradUTerm_smul_J (L ν : ℝ) (r : ℝ) (A : EquivJac L ν) (x : StokesPullDom L ν) :
    gradUTerm L ν (r • A) x = r • gradUTerm L ν A x := by
  have hJ : (r • A).val = r • A.val := rfl
  exact (congrArg (tubeJet1BilinCLM L ν (A := Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM
      (tubeDerivCLM L 1 ν Cartesian x.u.1)) hJ).trans
    (tubeJet1BilinCLM_smul_right (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM r _ A.val)

private theorem lapUCodBound_nonneg (L ν : ℝ) : 0 ≤ lapUCodBound L ν := by
  dsimp only [lapUCodBound]
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_) ?_
  · exact tubeJet0BilinBound_nonneg L ν _
  · exact norm_nonneg (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian))
  · exact tubeJet1BilinBound_nonneg L ν _
  · exact norm_nonneg (tubeDerivCLM L 1 ν Cartesian)
  · exact norm_nonneg (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian))

private theorem norm_lapUVal_le (L ν : ℝ) (J₁ J₂ : EquivJac L ν) (x : StokesPullDom L ν) :
    ‖lapUVal L ν J₁ J₂ x‖ ≤ lapUCodBound L ν * ‖J₁‖ * ‖J₂‖ * ‖x‖ := by
  change ‖lapUTuple L ν J₁ J₂ x‖ ≤ _
  have hB0 : 0 ≤ tubeJet0BilinBound L ν (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM :=
    tubeJet0BilinBound_nonneg L ν _
  have hB1 : 0 ≤ tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM :=
    tubeJet1BilinBound_nonneg L ν _
  have hGrad : ‖tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ x)‖ ≤
      ‖tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian)‖ *
        (tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
          (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
          ‖tubeDerivCLM L 1 ν Cartesian‖ * ‖J₁‖ * ‖x‖) :=
    ((tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (gradUTerm_norm_le L ν J₁ x)
        (norm_nonneg (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian))))
  have hDrop : ‖tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J₂.val‖ ≤
      ‖tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)‖ * ‖J₂‖ :=
    (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)).le_opNorm J₂.val
  have hRHS_nonneg : 0 ≤ tubeJet0BilinBound L ν (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
        (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM *
      (‖tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian)‖ *
        (tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
          (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
          ‖tubeDerivCLM L 1 ν Cartesian‖ * ‖J₁‖ * ‖x‖)) :=
    mul_nonneg hB0 (mul_nonneg (norm_nonneg (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian)))
      (mul_nonneg (mul_nonneg (mul_nonneg hB1 (norm_nonneg (tubeDerivCLM L 1 ν Cartesian)))
        (norm_nonneg J₁)) (norm_nonneg x)))
  have h0 : ‖lapUTuple L ν J₁ J₂ x‖ ≤
      tubeJet0BilinBound L ν (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
        (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM *
      ‖tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ x)‖ *
      ‖tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J₂.val‖ :=
    norm_tubeJet0BilinCLM_le (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM
      (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ x))
      (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J₂.val)
  have h1 := h0.trans (mul_le_mul (mul_le_mul_of_nonneg_left hGrad hB0) hDrop
    (norm_nonneg (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J₂.val)) hRHS_nonneg)
  exact h1.trans_eq (by dsimp only [lapUCodBound]; ring)

private theorem lapUTuple_add_x (L ν : ℝ) (J₁ J₂ : EquivJac L ν) (x y : StokesPullDom L ν) :
    lapUTuple L ν J₁ J₂ (x + y) = lapUTuple L ν J₁ J₂ x + lapUTuple L ν J₁ J₂ y := by
  have hD0 : tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ (x + y)) =
      tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ x) +
      tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ y) :=
    (congrArg (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian))
      (gradUTerm_add_x L ν J₁ x y)).trans
      (ContinuousLinearMap.map_add (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) _ _)
  dsimp only [lapUTuple]
  rw [hD0, tubeJet0BilinCLM_add_left (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM]

private theorem lapUTuple_smul_x (L ν : ℝ) (J₁ J₂ : EquivJac L ν) (r : ℝ)
    (x : StokesPullDom L ν) :
    lapUTuple L ν J₁ J₂ (r • x) = r • lapUTuple L ν J₁ J₂ x := by
  have hD0 : tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ (r • x)) =
      r • tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν J₁ x) :=
    (congrArg (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian))
      (gradUTerm_smul_x L ν J₁ r x)).trans
      (ContinuousLinearMap.map_smul (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) r _)
  dsimp only [lapUTuple]
  rw [hD0, tubeJet0BilinCLM_smul_left (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM]

private theorem lapUTuple_add_J2 (L ν : ℝ) (J₁ A B : EquivJac L ν) (x : StokesPullDom L ν) :
    lapUTuple L ν J₁ (A + B) x = lapUTuple L ν J₁ A x + lapUTuple L ν J₁ B x := by
  have hAB : (A + B).val = A.val + B.val := rfl
  have hDr : tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (A + B).val =
      tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) A.val +
      tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) B.val :=
    (congrArg (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) hAB).trans
      (ContinuousLinearMap.map_add (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) A.val B.val)
  dsimp only [lapUTuple]
  rw [hDr, tubeJet0BilinCLM_add_right (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM]

private theorem lapUTuple_smul_J2 (L ν : ℝ) (J₁ : EquivJac L ν) (r : ℝ) (A : EquivJac L ν)
    (x : StokesPullDom L ν) :
    lapUTuple L ν J₁ (r • A) x = r • lapUTuple L ν J₁ A x := by
  have hrA : (r • A).val = r • A.val := rfl
  have hDr : tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (r • A).val =
      r • tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) A.val :=
    (congrArg (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) hrA).trans
      (ContinuousLinearMap.map_smul (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) r A.val)
  dsimp only [lapUTuple]
  rw [hDr, tubeJet0BilinCLM_smul_right (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM]

private theorem lapUTuple_add_J1 (L ν : ℝ) (A B J₂ : EquivJac L ν) (x : StokesPullDom L ν) :
    lapUTuple L ν (A + B) J₂ x = lapUTuple L ν A J₂ x + lapUTuple L ν B J₂ x := by
  have hD0 : tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν (A + B) x) =
      tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν A x) +
      tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν B x) :=
    (congrArg (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian))
      (gradUTerm_add_J L ν A B x)).trans
      (ContinuousLinearMap.map_add (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) _ _)
  dsimp only [lapUTuple]
  rw [hD0, tubeJet0BilinCLM_add_left (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM]

private theorem lapUTuple_smul_J1 (L ν : ℝ) (r : ℝ) (A J₂ : EquivJac L ν)
    (x : StokesPullDom L ν) :
    lapUTuple L ν (r • A) J₂ x = r • lapUTuple L ν A J₂ x := by
  have hD0 : tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν (r • A) x) =
      r • tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (gradUTerm L ν A x) :=
    (congrArg (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian))
      (gradUTerm_smul_J L ν r A x)).trans
      (ContinuousLinearMap.map_smul (tubeDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) r _)
  dsimp only [lapUTuple]
  rw [hD0, tubeJet0BilinCLM_smul_left (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian) lapCompTraceCLM]

private def lapUOpOfJacsMap (L ν : ℝ) (J₁ J₂ : EquivJac L ν) :
    StokesPullDom L ν →ₗ[ℝ] StokesPullCod L ν where
  toFun x := ⟨lapUVal L ν J₁ J₂ x, 0, 0, 0⟩
  map_add' x y := StokesPullCod.ext (Subtype.ext (lapUTuple_add_x L ν J₁ J₂ x y))
    (tubePres_zero_add L 1 ν) (zero_add 0).symm (zero_add 0).symm
  map_smul' r x := StokesPullCod.ext (Subtype.ext (lapUTuple_smul_x L ν J₁ J₂ r x))
    (tubePres_smul_zero L 1 ν r) (smul_zero r).symm (mul_zero r).symm

private def lapUOpOfJacs (L ν : ℝ) (J₁ J₂ : EquivJac L ν) :
    StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  { toLinearMap := lapUOpOfJacsMap L ν J₁ J₂
    cont := AddMonoidHomClass.continuous_of_bound (lapUOpOfJacsMap L ν J₁ J₂)
      (lapUCodBound L ν * ‖J₁‖ * ‖J₂‖)
      fun x ↦ by
        change ‖(⟨lapUVal L ν J₁ J₂ x, 0, 0, 0⟩ : StokesPullCod L ν)‖ ≤ _
        rw [stokesPullCod_mk_mom_norm]
        exact norm_lapUVal_le L ν J₁ J₂ x }

private def lapUInnerMap (L ν : ℝ) (J₁ : EquivJac L ν) :
    EquivJac L ν →ₗ[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) where
  toFun := lapUOpOfJacs L ν J₁
  map_add' A B := ContinuousLinearMap.ext fun x ↦ StokesPullCod.ext
    (Subtype.ext (lapUTuple_add_J2 L ν J₁ A B x))
    (tubePres_zero_add L 1 ν) (zero_add 0).symm (zero_add 0).symm
  map_smul' r A := ContinuousLinearMap.ext fun x ↦ StokesPullCod.ext
    (Subtype.ext (lapUTuple_smul_J2 L ν J₁ r A x))
    (tubePres_smul_zero L 1 ν r) (smul_zero r).symm (mul_zero r).symm

private def lapUInnerCLM (L ν : ℝ) (J₁ : EquivJac L ν) :
    EquivJac L ν →L[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) :=
  { toLinearMap := lapUInnerMap L ν J₁
    cont := AddMonoidHomClass.continuous_of_bound (lapUInnerMap L ν J₁)
      (lapUCodBound L ν * ‖J₁‖)
      fun J₂ ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (lapUCodBound_nonneg L ν) (norm_nonneg J₁)) (norm_nonneg J₂))
        fun x ↦ by
          change ‖(⟨lapUVal L ν J₁ J₂ x, 0, 0, 0⟩ : StokesPullCod L ν)‖ ≤ _
          rw [stokesPullCod_mk_mom_norm]
          exact norm_lapUVal_le L ν J₁ J₂ x }

private def lapUBilinMap (L ν : ℝ) :
    EquivJac L ν →ₗ[ℝ] EquivJac L ν →L[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) where
  toFun := lapUInnerCLM L ν
  map_add' A B := ContinuousLinearMap.ext fun J₂ ↦ ContinuousLinearMap.ext fun x ↦
    StokesPullCod.ext (Subtype.ext (lapUTuple_add_J1 L ν A B J₂ x))
      (tubePres_zero_add L 1 ν) (zero_add 0).symm (zero_add 0).symm
  map_smul' r A := ContinuousLinearMap.ext fun J₂ ↦ ContinuousLinearMap.ext fun x ↦
    StokesPullCod.ext (Subtype.ext (lapUTuple_smul_J1 L ν r A J₂ x))
      (tubePres_smul_zero L 1 ν r) (smul_zero r).symm (mul_zero r).symm

private def lapUBilinCLM (L ν : ℝ) :
    EquivJac L ν →L[ℝ] EquivJac L ν →L[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) :=
  { toLinearMap := lapUBilinMap L ν
    cont := AddMonoidHomClass.continuous_of_bound (lapUBilinMap L ν) (lapUCodBound L ν)
      fun J₁ ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (lapUCodBound_nonneg L ν) (norm_nonneg J₁))
        fun J₂ ↦ ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg (lapUCodBound_nonneg L ν) (norm_nonneg J₁)) (norm_nonneg J₂))
          fun x ↦ by
            change ‖(⟨lapUVal L ν J₁ J₂ x, 0, 0, 0⟩ : StokesPullCod L ν)‖ ≤ _
            rw [stokesPullCod_mk_mom_norm]
            exact norm_lapUVal_le L ν J₁ J₂ x }

private def gradPTuple (L ν : ℝ) (J : EquivJac L ν) (x : StokesPullDom L ν) :
    TubeJetTuple L 0 ν Cartesian :=
  tubeJetCompLeftCLM L 0 ν gradVecCLM
    (tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ x.p.1)
      (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J.val))

private theorem gradPTuple_symm (L ν : ℝ) (J : EquivJac L ν) (x : StokesPullDom L ν)
    (T T_inv : Cartesian →L[ℝ] Cartesian)
    (hT_tube : ∀ y ∈ cylinderTube, T y ∈ cylinderTube)
    (hT_cl : ∀ y ∈ cylinderClosure, T y ∈ cylinderClosure)
    (hT_inv : T.comp T_inv = ContinuousLinearMap.id ℝ Cartesian)
    (hT_inv' : T_inv.comp T = ContinuousLinearMap.id ℝ Cartesian)
    (hJ : ∀ (y : ↥cylinderClosure) (v : Cartesian),
      tubeVal J.val ⟨T y.1, hT_cl y.1 y.2⟩ (T v) = T (tubeVal J.val y v))
    (hU_eq : ∀ y : ↥cylinderClosure, tubeVal x.u.1 ⟨T y.1, hT_cl y.1 y.2⟩ = T (tubeVal x.u.1 y))
    (hP_eq : ∀ y : ↥cylinderClosure, tubeVal x.p.1 ⟨T y.1, hT_cl y.1 y.2⟩ = tubeVal x.p.1 y)
    (hGrad : ∀ φ : Cartesian →L[ℝ] ℝ, gradVecCLM (φ.comp T_inv) = T (gradVecCLM φ))
    (y : ↥cylinderClosure) :
    tubeVal (gradPTuple L ν J x) ⟨T y.1, hT_cl y.1 y.2⟩ =
      T (tubeVal (gradPTuple L ν J x) y) := by
  have hSym := symmT_gradU L ν J J x T T_inv hT_tube hT_cl hT_inv hT_inv' hJ hJ hU_eq hP_eq
  dsimp only [gradPTuple]
  rw [tubeVal_tubeJetCompLeftCLM, tubeVal_tubeJetCompLeftCLM,
    tubeVal_tubeJet0BilinCLM (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] ℝ),
    tubeVal_tubeJet0BilinCLM (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] ℝ)]
  have hEqPhi : stokesCompScalarCLM
        (tubeVal (tubeDerivCLM L 0 ν ℝ x.p.1) ⟨T y.1, hT_cl y.1 y.2⟩)
        (tubeVal (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J.val) ⟨T y.1, hT_cl y.1 y.2⟩) =
      (stokesCompScalarCLM (tubeVal (tubeDerivCLM L 0 ν ℝ x.p.1) y)
        (tubeVal (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J.val) y)).comp T_inv := by
    ext v
    change tubeFDerivCLM L 0 ν ℝ x.p.1 ⟨T y.1, hT_cl y.1 y.2⟩
        (tubeVal J.val ⟨T y.1, hT_cl y.1 y.2⟩ v) =
      tubeFDerivCLM L 0 ν ℝ x.p.1 y (tubeVal J.val y (T_inv v))
    have hv : v = T (T_inv v) := (ContinuousLinearMap.ext_iff.mp hT_inv v).symm
    conv_lhs => rw [hv, hJ y _]
    exact hSym.2.2 y _
  rw [hEqPhi, hGrad]

private def gradPVal (L ν : ℝ) (J : EquivJac L ν) (x : StokesPullDom L ν) : TubeVel L 0 ν :=
  ⟨gradPTuple L ν J x, fun y ↦ ⟨fun θ ↦
    gradPTuple_symm L ν J x (rotateCylLin θ) (rotateCylLin (-θ))
      (fun z hz ↦ rotateCylLin_mem_cylinderTube θ hz)
      (fun z hz ↦ rotateCylLin_mem_cylinderClosure θ hz)
      (rotateCylLin_comp_neg θ) (by simpa using rotateCylLin_comp_neg (-θ))
      (J.rot θ) (fun z ↦ (x.u.2 z).1 θ) (fun z ↦ (x.p.2 z).1 θ)
      (gradVecCLM_comp_rotate θ) y,
    gradPTuple_symm L ν J x reflectCylLin reflectCylLin
      (fun z hz ↦ reflectCylLin_mem_cylinderTube hz)
      (fun z hz ↦ reflectCylLin_mem_cylinderClosure hz)
      reflectCylLin_comp_self reflectCylLin_comp_self
      J.ref (fun z ↦ (x.u.2 z).2) (fun z ↦ (x.p.2 z).2)
      gradVecCLM_comp_reflect y⟩⟩

private def gradPCodBound (L ν : ℝ) : ℝ :=
  ‖tubeJetCompLeftCLM L 0 ν gradVecCLM‖ *
    tubeJet0BilinBound L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM *
    ‖tubeDerivCLM L 0 ν ℝ‖ *
    ‖tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)‖

private theorem gradPCodBound_nonneg (L ν : ℝ) : 0 ≤ gradPCodBound L ν := by
  dsimp only [gradPCodBound]
  refine mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg (tubeJetCompLeftCLM L 0 ν gradVecCLM)) ?_)
    (norm_nonneg (tubeDerivCLM L 0 ν ℝ))) (norm_nonneg (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)))
  exact tubeJet0BilinBound_nonneg L ν _

private theorem norm_gradPVal_le (L ν : ℝ) (J : EquivJac L ν) (x : StokesPullDom L ν) :
    ‖gradPVal L ν J x‖ ≤ gradPCodBound L ν * ‖J‖ * ‖x‖ := by
  change ‖gradPTuple L ν J x‖ ≤ _
  have hB0 : 0 ≤ tubeJet0BilinBound L ν (A := Cartesian →L[ℝ] ℝ)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM :=
    tubeJet0BilinBound_nonneg L ν _
  have hx : ‖x.p.1‖ ≤ ‖x‖ := (le_max_left ‖x.p‖ ‖x.ell‖).trans (le_max_right ‖x.u‖ _)
  let G := tubeJetCompLeftCLM L 0 ν gradVecCLM
  let Dp := tubeDerivCLM L 0 ν ℝ
  let Dr := tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)
  let B0 := tubeJet0BilinBound L ν (A := Cartesian →L[ℝ] ℝ)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM
  have hDp : ‖Dp x.p.1‖ ≤ ‖Dp‖ * ‖x‖ :=
    (Dp.le_opNorm x.p.1).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg Dp))
  have hDr : ‖Dr J.val‖ ≤ ‖Dr‖ * ‖J‖ := Dr.le_opNorm J.val
  have hB : B0 * ‖Dp x.p.1‖ * ‖Dr J.val‖ ≤ B0 * (‖Dp‖ * ‖x‖) * (‖Dr‖ * ‖J‖) :=
    mul_le_mul (mul_le_mul_of_nonneg_left hDp hB0) hDr (norm_nonneg (Dr J.val))
      (mul_nonneg hB0 (mul_nonneg (norm_nonneg Dp) (norm_nonneg x)))
  have hG : ‖G (tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
        (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (Dp x.p.1) (Dr J.val))‖ ≤
      ‖G‖ * (B0 * (‖Dp‖ * ‖x‖) * (‖Dr‖ * ‖J‖)) :=
    (G.le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((norm_tubeJet0BilinCLM_le (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
        (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM _ _).trans hB) (norm_nonneg G))
  exact hG.trans_eq (by dsimp only [gradPCodBound, G, B0, Dp, Dr]; ring)

private def gradPOpOfJacMap (L ν : ℝ) (J : EquivJac L ν) :
    StokesPullDom L ν →ₗ[ℝ] StokesPullCod L ν where
  toFun x := ⟨gradPVal L ν J x, 0, 0, 0⟩
  map_add' x y := StokesPullCod.ext (Subtype.ext (by
    have hp : (x + y).p.1 = x.p.1 + y.p.1 := rfl
    have hD : tubeDerivCLM L 0 ν ℝ (x + y).p.1 =
        tubeDerivCLM L 0 ν ℝ x.p.1 + tubeDerivCLM L 0 ν ℝ y.p.1 :=
      (congrArg (tubeDerivCLM L 0 ν ℝ) hp).trans
        (ContinuousLinearMap.map_add (tubeDerivCLM L 0 ν ℝ) x.p.1 y.p.1)
    have hB : tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ (x + y).p.1)
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J.val) =
        tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ x.p.1)
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J.val) +
        tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ y.p.1)
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J.val) :=
      (congrArg (fun z ↦ tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ)
          (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM z
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J.val)) hD).trans
        (tubeJet0BilinCLM_add_left (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM _ _ _)
    exact (congrArg (tubeJetCompLeftCLM L 0 ν gradVecCLM) hB).trans
      (ContinuousLinearMap.map_add (tubeJetCompLeftCLM L 0 ν gradVecCLM) _ _)))
    (tubePres_zero_add L 1 ν) (zero_add 0).symm (zero_add 0).symm
  map_smul' r x := StokesPullCod.ext (Subtype.ext (by
    have hp : (r • x).p.1 = r • x.p.1 := rfl
    have hD : tubeDerivCLM L 0 ν ℝ (r • x).p.1 = r • tubeDerivCLM L 0 ν ℝ x.p.1 :=
      (congrArg (tubeDerivCLM L 0 ν ℝ) hp).trans
        (ContinuousLinearMap.map_smul (tubeDerivCLM L 0 ν ℝ) r x.p.1)
    have hB : tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ (r • x).p.1)
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J.val) =
        r • tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ x.p.1)
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J.val) :=
      (congrArg (fun z ↦ tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ)
          (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM z
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) J.val)) hD).trans
        (tubeJet0BilinCLM_smul_left (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM r _ _)
    exact (congrArg (tubeJetCompLeftCLM L 0 ν gradVecCLM) hB).trans
      (ContinuousLinearMap.map_smul (tubeJetCompLeftCLM L 0 ν gradVecCLM) r _)))
    (tubePres_smul_zero L 1 ν r) (smul_zero r).symm (mul_zero r).symm

private def gradPOpOfJac (L ν : ℝ) (J : EquivJac L ν) :
    StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  { toLinearMap := gradPOpOfJacMap L ν J
    cont := AddMonoidHomClass.continuous_of_bound (gradPOpOfJacMap L ν J)
      (gradPCodBound L ν * ‖J‖)
      fun x ↦ by
        change ‖(⟨gradPVal L ν J x, 0, 0, 0⟩ : StokesPullCod L ν)‖ ≤ _
        rw [stokesPullCod_mk_mom_norm]
        exact norm_gradPVal_le L ν J x }

private def gradPMap (L ν : ℝ) :
    EquivJac L ν →ₗ[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) where
  toFun := gradPOpOfJac L ν
  map_add' A B := ContinuousLinearMap.ext fun x ↦ StokesPullCod.ext (Subtype.ext (by
    have hAB : (A + B).val = A.val + B.val := rfl
    have hDr : tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (A + B).val =
        tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) A.val +
        tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) B.val :=
      (congrArg (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) hAB).trans
        (ContinuousLinearMap.map_add (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) A.val B.val)
    have hB : tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ x.p.1)
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (A + B).val) =
        tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ x.p.1)
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) A.val) +
        tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ x.p.1)
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) B.val) :=
      (congrArg (tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ x.p.1)) hDr).trans
        (tubeJet0BilinCLM_add_right (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM _ _ _)
    exact (congrArg (tubeJetCompLeftCLM L 0 ν gradVecCLM) hB).trans
      (ContinuousLinearMap.map_add (tubeJetCompLeftCLM L 0 ν gradVecCLM) _ _)))
    (tubePres_zero_add L 1 ν) (zero_add 0).symm (zero_add 0).symm
  map_smul' r A := ContinuousLinearMap.ext fun x ↦ StokesPullCod.ext (Subtype.ext (by
    have hrA : (r • A).val = r • A.val := rfl
    have hDr : tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (r • A).val =
        r • tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) A.val :=
      (congrArg (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) hrA).trans
        (ContinuousLinearMap.map_smul (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)) r A.val)
    have hB : tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ x.p.1)
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) (r • A).val) =
        r • tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ x.p.1)
          (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian) A.val) :=
      (congrArg (tubeJet0BilinCLM L ν (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM (tubeDerivCLM L 0 ν ℝ x.p.1)) hDr).trans
        (tubeJet0BilinCLM_smul_right (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
          (C := Cartesian →L[ℝ] ℝ) stokesCompScalarCLM r _ _)
    exact (congrArg (tubeJetCompLeftCLM L 0 ν gradVecCLM) hB).trans
      (ContinuousLinearMap.map_smul (tubeJetCompLeftCLM L 0 ν gradVecCLM) r _)))
    (tubePres_smul_zero L 1 ν r) (smul_zero r).symm (mul_zero r).symm

private def gradPCLM (L ν : ℝ) :
    EquivJac L ν →L[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) :=
  { toLinearMap := gradPMap L ν
    cont := AddMonoidHomClass.continuous_of_bound (gradPMap L ν) (gradPCodBound L ν)
      fun J ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (gradPCodBound_nonneg L ν) (norm_nonneg J))
        fun x ↦ by
          change ‖(⟨gradPVal L ν J x, 0, 0, 0⟩ : StokesPullCod L ν)‖ ≤ _
          rw [stokesPullCod_mk_mom_norm]
          exact norm_gradPVal_le L ν J x }

private def ellVal (L ν : ℝ) (x : StokesPullDom L ν) : TubeVel L 0 ν :=
  ⟨x.ell • tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)), fun y ↦ ⟨fun θ ↦ by
    change x.ell • tubeVal (tubeJet0Const L ν _) ⟨rotateCylLin θ y.1, _⟩ =
      rotateCylLin θ (x.ell • tubeVal (tubeJet0Const L ν _) y)
    rw [tubeVal_tubeJet0Const, tubeVal_tubeJet0Const, map_smul, rotateCylLin_single2], by
    change x.ell • tubeVal (tubeJet0Const L ν _) ⟨reflectCylLin y.1, _⟩ =
      reflectCylLin (x.ell • tubeVal (tubeJet0Const L ν _) y)
    rw [tubeVal_tubeJet0Const, tubeVal_tubeJet0Const, map_smul, reflectCylLin_single2]⟩⟩

private def ellOpMap (L ν : ℝ) : StokesPullDom L ν →ₗ[ℝ] StokesPullCod L ν where
  toFun x := ⟨ellVal L ν x, 0, 0, 0⟩
  map_add' x y := StokesPullCod.ext (Subtype.ext (by
    dsimp only [ellVal]; rw [show (x + y).ell = x.ell + y.ell from rfl, add_smul]; rfl))
    (tubePres_zero_add L 1 ν) (zero_add 0).symm (zero_add 0).symm
  map_smul' r x := StokesPullCod.ext (Subtype.ext (by
    dsimp only [ellVal]; rw [show (r • x).ell = r * x.ell from rfl, mul_smul]; rfl))
    (tubePres_smul_zero L 1 ν r) (smul_zero r).symm (mul_zero r).symm

private def ellOpCLM (L ν : ℝ) : StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  { toLinearMap := ellOpMap L ν
    cont := AddMonoidHomClass.continuous_of_bound (ellOpMap L ν)
      ‖tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖
      fun x ↦ by
        change ‖(⟨ellVal L ν x, 0, 0, 0⟩ : StokesPullCod L ν)‖ ≤ _
        rw [stokesPullCod_mk_mom_norm]
        change ‖x.ell • tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ ≤ _
        have hx : ‖x.ell‖ ≤ ‖x‖ := (le_max_right ‖x.p‖ ‖x.ell‖).trans (le_max_right ‖x.u‖ _)
        refine (norm_smul_le x.ell
          (tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))).trans ?_
        calc
          ‖x.ell‖ * ‖tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖
              = ‖tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ * ‖x.ell‖ :=
                mul_comm _ _
          _ ≤ ‖tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))‖ * ‖x‖ :=
                mul_le_mul_of_nonneg_left hx
                  (norm_nonneg (tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))) }

private def divVal (L ν : ℝ) (J : EquivJac L ν) (x : StokesPullDom L ν) : TubePres L 1 ν :=
  let divU := tubeJetCompLeftCLM L 1 ν divergenceCLM (gradUTerm L ν J x)
  ⟨divU, fun y ↦ ⟨fun θ ↦ by
    have hSym := symmT_gradU L ν J J x (rotateCylLin θ) (rotateCylLin (-θ))
      (fun z hz ↦ rotateCylLin_mem_cylinderTube θ hz)
      (fun z hz ↦ rotateCylLin_mem_cylinderClosure θ hz)
      (rotateCylLin_comp_neg θ) (by simpa using rotateCylLin_comp_neg (-θ))
      (J.rot θ) (J.rot θ) (fun z ↦ (x.u.2 z).1 θ) (fun z ↦ (x.p.2 z).1 θ)
    change tubeVal divU ⟨rotateCylLin θ y.1, rotateCylLin_mem_cylinderClosure θ y.2⟩ = tubeVal divU y
    dsimp only [divU]
    rw [tubeVal_tubeJetCompLeftCLM, tubeVal_tubeJetCompLeftCLM, hSym.1 y,
      divergenceCLM_congr_rotate], by
    have hSym := symmT_gradU L ν J J x reflectCylLin reflectCylLin
      (fun z hz ↦ reflectCylLin_mem_cylinderTube hz)
      (fun z hz ↦ reflectCylLin_mem_cylinderClosure hz)
      reflectCylLin_comp_self reflectCylLin_comp_self J.ref J.ref
      (fun z ↦ (x.u.2 z).2) (fun z ↦ (x.p.2 z).2)
    change tubeVal divU ⟨reflectCylLin y.1, reflectCylLin_mem_cylinderClosure y.2⟩ = tubeVal divU y
    dsimp only [divU]
    rw [tubeVal_tubeJetCompLeftCLM, tubeVal_tubeJetCompLeftCLM, hSym.1 y,
      divergenceCLM_congr_reflect]⟩⟩

private def divCodBound (L ν : ℝ) : ℝ :=
  ‖tubeJetCompLeftCLM L 1 ν divergenceCLM‖ *
    tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
    ‖tubeDerivCLM L 1 ν Cartesian‖

private theorem divCodBound_nonneg (L ν : ℝ) : 0 ≤ divCodBound L ν := by
  dsimp only [divCodBound]
  exact mul_nonneg (mul_nonneg (norm_nonneg (tubeJetCompLeftCLM L 1 ν divergenceCLM))
    (tubeJet1BilinBound_nonneg L ν (A := Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM))
    (norm_nonneg (tubeDerivCLM L 1 ν Cartesian))

private theorem norm_divVal_le (L ν : ℝ) (J : EquivJac L ν) (x : StokesPullDom L ν) :
    ‖divVal L ν J x‖ ≤ divCodBound L ν * ‖J‖ * ‖x‖ := by
  change ‖tubeJetCompLeftCLM L 1 ν divergenceCLM (gradUTerm L ν J x)‖ ≤ _
  let D := tubeJetCompLeftCLM L 1 ν divergenceCLM
  exact ((D.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (gradUTerm_norm_le L ν J x) (norm_nonneg D))).trans_eq
    (by dsimp only [divCodBound, D]; ring)

private def divOpOfJacMap (L ν : ℝ) (J : EquivJac L ν) :
    StokesPullDom L ν →ₗ[ℝ] StokesPullCod L ν where
  toFun x := ⟨0, divVal L ν J x, 0, 0⟩
  map_add' x y := StokesPullCod.ext (tubeVel_zero_add L 0 ν) (Subtype.ext
    ((congrArg (tubeJetCompLeftCLM L 1 ν divergenceCLM) (gradUTerm_add_x L ν J x y)).trans
      (ContinuousLinearMap.map_add (tubeJetCompLeftCLM L 1 ν divergenceCLM) _ _)))
    (zero_add 0).symm (zero_add 0).symm
  map_smul' r x := StokesPullCod.ext (tubeVel_smul_zero L 0 ν r) (Subtype.ext
    ((congrArg (tubeJetCompLeftCLM L 1 ν divergenceCLM) (gradUTerm_smul_x L ν J r x)).trans
      (ContinuousLinearMap.map_smul (tubeJetCompLeftCLM L 1 ν divergenceCLM) r _)))
    (smul_zero r).symm (mul_zero r).symm

private def divOpOfJac (L ν : ℝ) (J : EquivJac L ν) :
    StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  { toLinearMap := divOpOfJacMap L ν J
    cont := AddMonoidHomClass.continuous_of_bound (divOpOfJacMap L ν J)
      (divCodBound L ν * ‖J‖)
      fun x ↦ by
        change ‖(⟨0, divVal L ν J x, 0, 0⟩ : StokesPullCod L ν)‖ ≤ _
        rw [stokesPullCod_mk_div_norm]
        exact norm_divVal_le L ν J x }

private def divMap (L ν : ℝ) :
    EquivJac L ν →ₗ[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) where
  toFun := divOpOfJac L ν
  map_add' A B := ContinuousLinearMap.ext fun x ↦ StokesPullCod.ext (tubeVel_zero_add L 0 ν)
    (Subtype.ext ((congrArg (tubeJetCompLeftCLM L 1 ν divergenceCLM)
      (gradUTerm_add_J L ν A B x)).trans
      (ContinuousLinearMap.map_add (tubeJetCompLeftCLM L 1 ν divergenceCLM) _ _)))
    (zero_add 0).symm (zero_add 0).symm
  map_smul' r A := ContinuousLinearMap.ext fun x ↦ StokesPullCod.ext (tubeVel_smul_zero L 0 ν r)
    (Subtype.ext ((congrArg (tubeJetCompLeftCLM L 1 ν divergenceCLM)
      (gradUTerm_smul_J L ν r A x)).trans
      (ContinuousLinearMap.map_smul (tubeJetCompLeftCLM L 1 ν divergenceCLM) r _)))
    (smul_zero r).symm (mul_zero r).symm

private def divCLM (L ν : ℝ) :
    EquivJac L ν →L[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) :=
  { toLinearMap := divMap L ν
    cont := AddMonoidHomClass.continuous_of_bound (divMap L ν) (divCodBound L ν)
      fun J ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (divCodBound_nonneg L ν) (norm_nonneg J))
        fun x ↦ by
          change ‖(⟨0, divVal L ν J x, 0, 0⟩ : StokesPullCod L ν)‖ ≤ _
          rw [stokesPullCod_mk_div_norm]
          exact norm_divVal_le L ν J x }

private def mkWallProfile {L ν : ℝ} (i : Fin 3) (v : HolderProfile L 1 ν) : WallProfile L ν :=
  if i = 0 then (v, 0) else (0, v)

private theorem mkWallProfile_add {L ν : ℝ} (i : Fin 3) (a b : HolderProfile L 1 ν) :
    mkWallProfile i (a + b) = mkWallProfile i a + mkWallProfile i b := by
  by_cases hi : i = 0 <;> simp [mkWallProfile, hi]

private theorem mkWallProfile_smul {L ν : ℝ} (i : Fin 3) (r : ℝ) (a : HolderProfile L 1 ν) :
    mkWallProfile i (r • a) = r • mkWallProfile i a := by
  by_cases hi : i = 0 <;> simp [mkWallProfile, hi]

private theorem norm_mkWallProfile_le {L ν : ℝ} (i : Fin 3) (a : HolderProfile L 1 ν) :
    ‖mkWallProfile i a‖ ≤ ‖a‖ := by
  by_cases hi : i = 0 <;> simp [mkWallProfile, hi, norm_nonneg]

private def wallMatBound (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (η : ℝ) (i k : Fin 3) : ℝ :=
  ‖holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le‖ *
    ‖tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressMatColCLM η k))‖ *
    tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM *
    ‖tubeDerivCLM L 1 ν Cartesian‖

private theorem wallMatBound_nonneg (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (η : ℝ) (i k : Fin 3) : 0 ≤ wallMatBound L hν₀ hν₁ η i k := by
  dsimp only [wallMatBound]
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (norm_nonneg (holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le))
    (norm_nonneg (tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressMatColCLM η k)))))
    (tubeJet1BilinBound_nonneg L ν (A := Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM))
    (norm_nonneg (tubeDerivCLM L 1 ν Cartesian))

private def wallMatTerm (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (η : ℝ) (i k : Fin 3) (w : HolderProfile L 1 ν) (J : EquivJac L ν) (x : StokesPullDom L ν) :
    HolderProfile L 1 ν :=
  holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le w
    (tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressMatColCLM η k))
      (gradUTerm L ν J x))

private theorem norm_wallMatTerm_le (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (η : ℝ) (i k : Fin 3) (w : HolderProfile L 1 ν) (J : EquivJac L ν) (x : StokesPullDom L ν) :
    ‖wallMatTerm L hν₀ hν₁ η i k w J x‖ ≤ wallMatBound L hν₀ hν₁ η i k * ‖w‖ * ‖J‖ * ‖x‖ := by
  let mul1 := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let trOp := tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressMatColCLM η k))
  let B1 := tubeJet1BilinBound L ν (A := Cartesian →L[ℝ] Cartesian)
    (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian →L[ℝ] Cartesian) stokesCompCLM
  have hw : ‖mul1 w‖ ≤ ‖mul1‖ * ‖w‖ := mul1.le_opNorm w
  have htr : ‖trOp (gradUTerm L ν J x)‖ ≤
      ‖trOp‖ * (B1 * ‖tubeDerivCLM L 1 ν Cartesian‖ * ‖J‖ * ‖x‖) :=
    (trOp.le_opNorm _).trans (mul_le_mul_of_nonneg_left (gradUTerm_norm_le L ν J x) (norm_nonneg trOp))
  have hmul : ‖mul1 w‖ * ‖trOp (gradUTerm L ν J x)‖ ≤
      (‖mul1‖ * ‖w‖) * (‖trOp‖ * (B1 * ‖tubeDerivCLM L 1 ν Cartesian‖ * ‖J‖ * ‖x‖)) :=
    mul_le_mul hw htr (norm_nonneg (trOp (gradUTerm L ν J x)))
      (mul_nonneg (norm_nonneg mul1) (norm_nonneg w))
  exact ((mul1 w).le_opNorm _).trans (hmul.trans_eq (by
    dsimp only [wallMatBound, mul1, trOp, B1]; ring))

private def wallMatOpMap (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (η : ℝ) (i k : Fin 3) (w : HolderProfile L 1 ν) (J : EquivJac L ν) :
    StokesPullDom L ν →ₗ[ℝ] StokesPullCod L ν where
  toFun x := ⟨0, 0, mkWallProfile i (wallMatTerm L hν₀ hν₁ η i k w J x), 0⟩
  map_add' x y := StokesPullCod.ext (tubeVel_zero_add L 0 ν) (tubePres_zero_add L 1 ν) (by
    let mul1 := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
    let trOp := tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressMatColCLM η k))
    have htr : trOp (gradUTerm L ν J (x + y)) =
        trOp (gradUTerm L ν J x) + trOp (gradUTerm L ν J y) :=
      (congrArg trOp (gradUTerm_add_x L ν J x y)).trans (map_add trOp _ _)
    have hm : mul1 w (trOp (gradUTerm L ν J (x + y))) =
        mul1 w (trOp (gradUTerm L ν J x)) + mul1 w (trOp (gradUTerm L ν J y)) :=
      (congrArg (mul1 w) htr).trans (map_add (mul1 w) _ _)
    exact (congrArg (mkWallProfile i) hm).trans (mkWallProfile_add i _ _)) (zero_add 0).symm
  map_smul' r x := StokesPullCod.ext (tubeVel_smul_zero L 0 ν r) (tubePres_smul_zero L 1 ν r) (by
    let mul1 := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
    let trOp := tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressMatColCLM η k))
    have htr : trOp (gradUTerm L ν J (r • x)) = r • trOp (gradUTerm L ν J x) :=
      (congrArg trOp (gradUTerm_smul_x L ν J r x)).trans (map_smul trOp r _)
    have hm : mul1 w (trOp (gradUTerm L ν J (r • x))) = r • mul1 w (trOp (gradUTerm L ν J x)) :=
      (congrArg (mul1 w) htr).trans (map_smul (mul1 w) r _)
    exact (congrArg (mkWallProfile i) hm).trans (mkWallProfile_smul i r _)) (mul_zero r).symm

private def wallMatOp (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (η : ℝ) (i k : Fin 3) (w : HolderProfile L 1 ν) (J : EquivJac L ν) :
    StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  { toLinearMap := wallMatOpMap L hν₀ hν₁ η i k w J
    cont := AddMonoidHomClass.continuous_of_bound (wallMatOpMap L hν₀ hν₁ η i k w J)
      (wallMatBound L hν₀ hν₁ η i k * ‖w‖ * ‖J‖)
      fun x ↦ by
        change ‖(⟨0, 0, mkWallProfile i (wallMatTerm L hν₀ hν₁ η i k w J x), 0⟩ :
          StokesPullCod L ν)‖ ≤ _
        rw [stokesPullCod_mk_wall_norm]
        exact (norm_mkWallProfile_le i _).trans
          (norm_wallMatTerm_le L hν₀ hν₁ η i k w J x) }

private def wallMatInnerMap (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (η : ℝ) (i k : Fin 3) (w : HolderProfile L 1 ν) :
    EquivJac L ν →ₗ[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) where
  toFun := wallMatOp L hν₀ hν₁ η i k w
  map_add' A B := ContinuousLinearMap.ext fun x ↦
    StokesPullCod.ext (tubeVel_zero_add L 0 ν) (tubePres_zero_add L 1 ν) (by
      let mul1 := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
      let trOp := tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressMatColCLM η k))
      have htr : trOp (gradUTerm L ν (A + B) x) =
          trOp (gradUTerm L ν A x) + trOp (gradUTerm L ν B x) :=
        (congrArg trOp (gradUTerm_add_J L ν A B x)).trans (map_add trOp _ _)
      have hm : mul1 w (trOp (gradUTerm L ν (A + B) x)) =
          mul1 w (trOp (gradUTerm L ν A x)) + mul1 w (trOp (gradUTerm L ν B x)) :=
        (congrArg (mul1 w) htr).trans (map_add (mul1 w) _ _)
      exact (congrArg (mkWallProfile i) hm).trans (mkWallProfile_add i _ _)) (zero_add 0).symm
  map_smul' r A := ContinuousLinearMap.ext fun x ↦
    StokesPullCod.ext (tubeVel_smul_zero L 0 ν r) (tubePres_smul_zero L 1 ν r) (by
      let mul1 := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
      let trOp := tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressMatColCLM η k))
      have htr : trOp (gradUTerm L ν (r • A) x) = r • trOp (gradUTerm L ν A x) :=
        (congrArg trOp (gradUTerm_smul_J L ν r A x)).trans (map_smul trOp r _)
      have hm : mul1 w (trOp (gradUTerm L ν (r • A) x)) =
          r • mul1 w (trOp (gradUTerm L ν A x)) :=
        (congrArg (mul1 w) htr).trans (map_smul (mul1 w) r _)
      exact (congrArg (mkWallProfile i) hm).trans (mkWallProfile_smul i r _)) (mul_zero r).symm

private def wallMatInnerCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (η : ℝ) (i k : Fin 3) (w : HolderProfile L 1 ν) :
    EquivJac L ν →L[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) :=
  { toLinearMap := wallMatInnerMap L hν₀ hν₁ η i k w
    cont := AddMonoidHomClass.continuous_of_bound (wallMatInnerMap L hν₀ hν₁ η i k w)
      (wallMatBound L hν₀ hν₁ η i k * ‖w‖)
      fun J ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (wallMatBound_nonneg L hν₀ hν₁ η i k) (norm_nonneg w))
          (norm_nonneg J))
        fun x ↦ by
          change ‖(⟨0, 0, mkWallProfile i (wallMatTerm L hν₀ hν₁ η i k w J x), 0⟩ :
            StokesPullCod L ν)‖ ≤ _
          rw [stokesPullCod_mk_wall_norm]
          exact (norm_mkWallProfile_le i _).trans
            (norm_wallMatTerm_le L hν₀ hν₁ η i k w J x) }

private def wallMatBilinMap (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (η : ℝ) (i k : Fin 3) :
    HolderProfile L 1 ν →ₗ[ℝ] EquivJac L ν →L[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) where
  toFun := wallMatInnerCLM L hν₀ hν₁ η i k
  map_add' w₁ w₂ := ContinuousLinearMap.ext fun J ↦ ContinuousLinearMap.ext fun x ↦
    StokesPullCod.ext (tubeVel_zero_add L 0 ν) (tubePres_zero_add L 1 ν) (by
      change mkWallProfile i (wallMatTerm L hν₀ hν₁ η i k (w₁ + w₂) J x) =
        mkWallProfile i (wallMatTerm L hν₀ hν₁ η i k w₁ J x) +
        mkWallProfile i (wallMatTerm L hν₀ hν₁ η i k w₂ J x)
      dsimp only [wallMatTerm]
      rw [map_add, add_apply, mkWallProfile_add]) (zero_add 0).symm
  map_smul' r w := ContinuousLinearMap.ext fun J ↦ ContinuousLinearMap.ext fun x ↦
    StokesPullCod.ext (tubeVel_smul_zero L 0 ν r) (tubePres_smul_zero L 1 ν r) (by
      change mkWallProfile i (wallMatTerm L hν₀ hν₁ η i k (r • w) J x) =
        r • mkWallProfile i (wallMatTerm L hν₀ hν₁ η i k w J x)
      dsimp only [wallMatTerm]
      rw [map_smul, smul_apply, mkWallProfile_smul]) (mul_zero r).symm

private def wallMatBilinCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (η : ℝ) (i k : Fin 3) :
    HolderProfile L 1 ν →L[ℝ] EquivJac L ν →L[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) :=
  { toLinearMap := wallMatBilinMap L hν₀ hν₁ η i k
    cont := AddMonoidHomClass.continuous_of_bound (wallMatBilinMap L hν₀ hν₁ η i k)
      (wallMatBound L hν₀ hν₁ η i k)
      fun w ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (wallMatBound_nonneg L hν₀ hν₁ η i k) (norm_nonneg w))
        fun J ↦ ContinuousLinearMap.opNorm_le_bound _
          (mul_nonneg (mul_nonneg (wallMatBound_nonneg L hν₀ hν₁ η i k) (norm_nonneg w))
            (norm_nonneg J))
          fun x ↦ by
            change ‖(⟨0, 0, mkWallProfile i (wallMatTerm L hν₀ hν₁ η i k w J x), 0⟩ :
              StokesPullCod L ν)‖ ≤ _
            rw [stokesPullCod_mk_wall_norm]
            exact (norm_mkWallProfile_le i _).trans
              (norm_wallMatTerm_le L hν₀ hν₁ η i k w J x) }

private def wallPresBound (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (i k : Fin 3) : ℝ :=
  ‖holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le‖ *
    ‖tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressPresColCLM k))‖

private theorem wallPresBound_nonneg (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (i k : Fin 3) : 0 ≤ wallPresBound L hν₀ hν₁ i k := by
  dsimp only [wallPresBound]
  exact mul_nonneg (norm_nonneg (holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le))
    (norm_nonneg (tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressPresColCLM k))))

private def wallPresTerm (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (i k : Fin 3) (w : HolderProfile L 1 ν) (x : StokesPullDom L ν) :
    HolderProfile L 1 ν :=
  holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le w
    (tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressPresColCLM k)) x.p.1)

private theorem norm_wallPresTerm_le (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (i k : Fin 3) (w : HolderProfile L 1 ν) (x : StokesPullDom L ν) :
    ‖wallPresTerm L hν₀ hν₁ i k w x‖ ≤ wallPresBound L hν₀ hν₁ i k * ‖w‖ * ‖x‖ := by
  let mul1 := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let trOp := tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressPresColCLM k))
  have hx : ‖x.p.1‖ ≤ ‖x‖ := (le_max_left ‖x.p‖ ‖x.ell‖).trans (le_max_right ‖x.u‖ _)
  calc
    ‖wallPresTerm L hν₀ hν₁ i k w x‖
        ≤ ‖mul1 w‖ * ‖trOp x.p.1‖ := (mul1 w).le_opNorm _
    _ ≤ (‖mul1‖ * ‖w‖) * (‖trOp‖ * ‖x.p.1‖) :=
        mul_le_mul (mul1.le_opNorm w) (trOp.le_opNorm x.p.1) (norm_nonneg (trOp x.p.1))
          (mul_nonneg (norm_nonneg mul1) (norm_nonneg w))
    _ ≤ (‖mul1‖ * ‖w‖) * (‖trOp‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (norm_nonneg trOp))
          (mul_nonneg (norm_nonneg mul1) (norm_nonneg w))
    _ = wallPresBound L hν₀ hν₁ i k * ‖w‖ * ‖x‖ := by
        dsimp only [wallPresBound, mul1, trOp]; ring

private def wallPresOpMap (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (i k : Fin 3) (w : HolderProfile L 1 ν) :
    StokesPullDom L ν →ₗ[ℝ] StokesPullCod L ν where
  toFun x := ⟨0, 0, mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w x), 0⟩
  map_add' x y := StokesPullCod.ext (tubeVel_zero_add L 0 ν) (tubePres_zero_add L 1 ν) (by
    change mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w (x + y)) =
      mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w x) +
      mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w y)
    dsimp only [wallPresTerm]
    rw [show (x + y).p.1 = x.p.1 + y.p.1 from rfl, map_add, map_add, mkWallProfile_add])
    (zero_add 0).symm
  map_smul' r x := StokesPullCod.ext (tubeVel_smul_zero L 0 ν r) (tubePres_smul_zero L 1 ν r) (by
    change mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w (r • x)) =
      r • mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w x)
    dsimp only [wallPresTerm]
    rw [show (r • x).p.1 = r • x.p.1 from rfl, map_smul, map_smul, mkWallProfile_smul])
    (mul_zero r).symm

private def wallPresOp (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (i k : Fin 3) (w : HolderProfile L 1 ν) :
    StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  { toLinearMap := wallPresOpMap L hν₀ hν₁ i k w
    cont := AddMonoidHomClass.continuous_of_bound (wallPresOpMap L hν₀ hν₁ i k w)
      (wallPresBound L hν₀ hν₁ i k * ‖w‖)
      fun x ↦ by
        change ‖(⟨0, 0, mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w x), 0⟩ :
          StokesPullCod L ν)‖ ≤ _
        rw [stokesPullCod_mk_wall_norm]
        exact (norm_mkWallProfile_le i _).trans
          (norm_wallPresTerm_le L hν₀ hν₁ i k w x) }

private def wallPresMap (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (i k : Fin 3) :
    HolderProfile L 1 ν →ₗ[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) where
  toFun := wallPresOp L hν₀ hν₁ i k
  map_add' w₁ w₂ := ContinuousLinearMap.ext fun x ↦
    StokesPullCod.ext (tubeVel_zero_add L 0 ν) (tubePres_zero_add L 1 ν) (by
      change mkWallProfile i (wallPresTerm L hν₀ hν₁ i k (w₁ + w₂) x) =
        mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w₁ x) +
        mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w₂ x)
      dsimp only [wallPresTerm]
      rw [map_add, add_apply, mkWallProfile_add]) (zero_add 0).symm
  map_smul' r w := ContinuousLinearMap.ext fun x ↦
    StokesPullCod.ext (tubeVel_smul_zero L 0 ν r) (tubePres_smul_zero L 1 ν r) (by
      change mkWallProfile i (wallPresTerm L hν₀ hν₁ i k (r • w) x) =
        r • mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w x)
      dsimp only [wallPresTerm]
      rw [map_smul, smul_apply, mkWallProfile_smul]) (mul_zero r).symm

private def wallPresCLM (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (i k : Fin 3) :
    HolderProfile L 1 ν →L[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) :=
  { toLinearMap := wallPresMap L hν₀ hν₁ i k
    cont := AddMonoidHomClass.continuous_of_bound (wallPresMap L hν₀ hν₁ i k)
      (wallPresBound L hν₀ hν₁ i k)
      fun w ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (wallPresBound_nonneg L hν₀ hν₁ i k) (norm_nonneg w))
        fun x ↦ by
          change ‖(⟨0, 0, mkWallProfile i (wallPresTerm L hν₀ hν₁ i k w x), 0⟩ :
            StokesPullCod L ν)‖ ≤ _
          rw [stokesPullCod_mk_wall_norm]
          exact (norm_mkWallProfile_le i _).trans
            (norm_wallPresTerm_le L hν₀ hν₁ i k w x) }

private def axOpMap (L : ℝ) [Fact (0 < L)] (ν : ℝ) (hSq : HolderProfile L 1 ν) :
    StokesPullDom L ν →ₗ[ℝ] StokesPullCod L ν where
  toFun x := ⟨0, 0, 0, axialMeanCLM L hSq x.u.1⟩
  map_add' x y := StokesPullCod.ext (tubeVel_zero_add L 0 ν) (tubePres_zero_add L 1 ν)
    (zero_add 0).symm (by
      change axialMeanCLM L hSq (x.u.1 + y.u.1) = axialMeanCLM L hSq x.u.1 + axialMeanCLM L hSq y.u.1
      exact map_add _ _ _)
  map_smul' r x := StokesPullCod.ext (tubeVel_smul_zero L 0 ν r) (tubePres_smul_zero L 1 ν r)
    (smul_zero r).symm (by
      change axialMeanCLM L hSq (r • x.u.1) = r * axialMeanCLM L hSq x.u.1
      exact map_smul _ _ _)

private theorem norm_axOp_le (L : ℝ) [Fact (0 < L)] (ν : ℝ) (hSq : HolderProfile L 1 ν)
    (x : StokesPullDom L ν) :
    ‖axialMeanCLM L (ν := ν) hSq x.u.1‖ ≤ 2 * Real.pi * L * ‖hSq‖ * ‖x‖ := by
  have hL : (0 : ℝ) < L := Fact.out
  have hx : ‖x.u.1‖ ≤ ‖x‖ := le_max_left ‖x.u‖ (max ‖x.p‖ ‖x.ell‖)
  exact (norm_axialMeanCLM_apply_le L hSq x.u.1).trans
    (mul_le_mul_of_nonneg_left hx (mul_nonneg (mul_nonneg (by positivity) hL.le) (norm_nonneg hSq)))

private def axOp (L : ℝ) [Fact (0 < L)] (ν : ℝ) (hSq : HolderProfile L 1 ν) :
    StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  { toLinearMap := axOpMap L ν hSq
    cont := AddMonoidHomClass.continuous_of_bound (axOpMap L ν hSq)
      (2 * Real.pi * L * ‖hSq‖)
      fun x ↦ by
        change ‖(⟨0, 0, 0, axialMeanCLM L (ν := ν) hSq x.u.1⟩ : StokesPullCod L ν)‖ ≤ _
        rw [stokesPullCod_mk_ax_norm]
        exact norm_axOp_le L ν hSq x }

private def axMap (L : ℝ) [Fact (0 < L)] (ν : ℝ) :
    HolderProfile L 1 ν →ₗ[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) where
  toFun := axOp L ν
  map_add' h₁ h₂ := ContinuousLinearMap.ext fun x ↦
    StokesPullCod.ext (tubeVel_zero_add L 0 ν) (tubePres_zero_add L 1 ν) (zero_add 0).symm (by
      change axialMeanCLM L (ν := ν) (h₁ + h₂) x.u.1 =
        axialMeanCLM L (ν := ν) h₁ x.u.1 + axialMeanCLM L (ν := ν) h₂ x.u.1
      rw [map_add, add_apply])
  map_smul' r h := ContinuousLinearMap.ext fun x ↦
    StokesPullCod.ext (tubeVel_smul_zero L 0 ν r) (tubePres_smul_zero L 1 ν r) (smul_zero r).symm (by
      change axialMeanCLM L (ν := ν) (r • h) x.u.1 = r * axialMeanCLM L (ν := ν) h x.u.1
      rw [map_smul, smul_apply]; rfl)

private def axCLM (L : ℝ) [Fact (0 < L)] (ν : ℝ) :
    HolderProfile L 1 ν →L[ℝ] (StokesPullDom L ν →L[ℝ] StokesPullCod L ν) :=
  { toLinearMap := axMap L ν
    cont := AddMonoidHomClass.continuous_of_bound (axMap L ν) (2 * Real.pi * L)
      fun hSq ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg (mul_nonneg (by positivity) (Fact.out : (0 : ℝ) < L).le) (norm_nonneg hSq))
        fun x ↦ by
          change ‖(⟨0, 0, 0, axialMeanCLM L (ν := ν) hSq x.u.1⟩ : StokesPullCod L ν)‖ ≤ _
          rw [stokesPullCod_mk_ax_norm]
          exact norm_axOp_le L ν hSq x }

private theorem analyticOnNhd_pullCoeff_a (L : ℝ) (ν : ℝ) :
    AnalyticOnNhd ℝ (fun c : PullCoeff L ν ↦ c.1) univ := fun _ _ ↦ analyticAt_fst

private theorem analyticOnNhd_pullCoeff_b (L : ℝ) (ν : ℝ) :
    AnalyticOnNhd ℝ (fun c : PullCoeff L ν ↦ c.2.1) univ := fun _ _ ↦
  analyticAt_fst.comp analyticAt_snd

private theorem analyticOnNhd_pullCoeff_nInv (L : ℝ) (ν : ℝ) :
    AnalyticOnNhd ℝ (fun c : PullCoeff L ν ↦ c.2.2.1) univ := fun _ _ ↦
  analyticAt_fst.comp (analyticAt_snd.comp analyticAt_snd)

private theorem analyticOnNhd_pullCoeff_hp1 (L : ℝ) (ν : ℝ) :
    AnalyticOnNhd ℝ (fun c : PullCoeff L ν ↦ c.2.2.2.1) univ := fun _ _ ↦
  analyticAt_fst.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))

private theorem analyticOnNhd_pullCoeff_hSq (L : ℝ) (ν : ℝ) :
    AnalyticOnNhd ℝ (fun c : PullCoeff L ν ↦ c.2.2.2.2) univ := fun _ _ ↦
  analyticAt_snd.comp (analyticAt_snd.comp (analyticAt_snd.comp analyticAt_snd))

private def pullJac (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (c : PullCoeff L ν) : EquivJac L ν :=
  equivJacOfProfiles L hν₀ hν₁ c.1 c.2.1

private theorem analyticAt_pullJac (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (c : PullCoeff L ν) : AnalyticAt ℝ (pullJac L hν₀ hν₁) c :=
  AnalyticAt.comp (f := fun x : PullCoeff L ν ↦ (x.1, x.2.1))
    (analyticOnNhd_equivJacOfProfiles L hν₀ hν₁ (c.1, c.2.1) (mem_univ _))
    ((analyticOnNhd_pullCoeff_a L ν c (mem_univ _)).prod
      (analyticOnNhd_pullCoeff_b L ν c (mem_univ _)))

private def pullNAx (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (c : PullCoeff L ν) : HolderProfile L 1 ν :=
  holderProfileMul (L := L) (k := 1) hν₀ hν₁ c.2.2.1 c.2.2.2.1

private theorem analyticAt_pullNAx (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1)
    (c : PullCoeff L ν) : AnalyticAt ℝ (pullNAx L hν₀ hν₁) c :=
  ((holderProfileMul (L := L) (k := 1) hν₀ hν₁).analyticAt_bilinear _).comp
    ((analyticOnNhd_pullCoeff_nInv L ν c (mem_univ _)).prod
      (analyticOnNhd_pullCoeff_hp1 L ν c (mem_univ _)))

private def pullMainOp (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (c : PullCoeff L ν) : StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  (-η) • lapUBilinCLM L ν (pullJac L hν₀.le hν₁.le c) (pullJac L hν₀.le hν₁.le c) +
    gradPCLM L ν (pullJac L hν₀.le hν₁.le c) - ellOpCLM L ν

private theorem analyticAt_clm_smul_diag {E F G : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (r : ℝ) (B : F →L[ℝ] F →L[ℝ] G) {f : E → F} {x : E} (hf : AnalyticAt ℝ f x) :
    AnalyticAt ℝ (fun p ↦ r • B (f p) (f p)) x := by
  have hB : AnalyticAt ℝ (fun p ↦ B (f p) (f p)) x :=
    (B.analyticAt_bilinear _).comp (hf.prod hf)
  exact (analyticAt_const : AnalyticAt ℝ (fun _ : E ↦ r) x).smul hB

private theorem analyticAt_pullLap (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) :
    AnalyticAt ℝ (fun p ↦ (-η) • lapUBilinCLM L ν (pullJac L hν₀.le hν₁.le p)
      (pullJac L hν₀.le hν₁.le p)) c :=
  analyticAt_clm_smul_diag (-η) (lapUBilinCLM L ν) (analyticAt_pullJac L hν₀.le hν₁.le c)

private theorem analyticAt_pullMainOp (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) :
    AnalyticAt ℝ (pullMainOp L η hν₀ hν₁) c := by
  have hJ := analyticAt_pullJac L hν₀.le hν₁.le c
  have hLap := analyticAt_pullLap L η hν₀ hν₁ c
  have hGradP : AnalyticAt ℝ (fun p ↦ gradPCLM L ν (pullJac L hν₀.le hν₁.le p)) c :=
    ((gradPCLM L ν).analyticAt _).comp hJ
  change AnalyticAt ℝ (fun p ↦
    (-η) • lapUBilinCLM L ν (pullJac L hν₀.le hν₁.le p) (pullJac L hν₀.le hν₁.le p) +
      gradPCLM L ν (pullJac L hν₀.le hν₁.le p) - ellOpCLM L ν) c
  exact (hLap.add hGradP).sub analyticAt_const

private def pullWallTermOp (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (i k : Fin 3) (wF : PullCoeff L ν → HolderProfile L 1 ν) (c : PullCoeff L ν) :
    StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  wallMatBilinCLM L hν₀ hν₁ η i k (wF c) (pullJac L hν₀.le hν₁.le c) +
    wallPresCLM L hν₀ hν₁ i k (wF c)

private theorem analyticAt_pullWallTermOp (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (i k : Fin 3) (wF : PullCoeff L ν → HolderProfile L 1 ν)
    (c : PullCoeff L ν) (hw : AnalyticAt ℝ wF c) :
    AnalyticAt ℝ (pullWallTermOp L η hν₀ hν₁ i k wF) c :=
  (((wallMatBilinCLM L hν₀ hν₁ η i k).analyticAt_bilinear _).comp
    (hw.prod (analyticAt_pullJac L hν₀.le hν₁.le c))).add
    (((wallPresCLM L hν₀ hν₁ i k).analyticAt _).comp hw)

private def pullWallOp (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (c : PullCoeff L ν) : StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  pullWallTermOp L η hν₀ hν₁ 0 0 (fun p ↦ p.2.2.1) c -
    pullWallTermOp L η hν₀ hν₁ 0 2 (pullNAx L hν₀.le hν₁.le) c +
    pullWallTermOp L η hν₀ hν₁ 2 0 (fun p ↦ p.2.2.1) c -
    pullWallTermOp L η hν₀ hν₁ 2 2 (pullNAx L hν₀.le hν₁.le) c

private theorem analyticAt_pullWallOp (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) :
    AnalyticAt ℝ (pullWallOp L η hν₀ hν₁) c :=
  have hn := analyticOnNhd_pullCoeff_nInv L ν c (mem_univ _)
  have hna := analyticAt_pullNAx L hν₀.le hν₁.le c
  (((analyticAt_pullWallTermOp L η hν₀ hν₁ 0 0 _ c hn).sub
    (analyticAt_pullWallTermOp L η hν₀ hν₁ 0 2 _ c hna)).add
    (analyticAt_pullWallTermOp L η hν₀ hν₁ 2 0 _ c hn)).sub
    (analyticAt_pullWallTermOp L η hν₀ hν₁ 2 2 _ c hna)

/-- Pulled Stokes operator `StokesPullDom L ν →L[ℝ] StokesPullCod L ν`
parameterized polynomially by `c : PullCoeff L ν`. -/
def stokesPullOpOfCoeff (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) :
    StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  pullMainOp L η hν₀ hν₁ c + divCLM L ν (pullJac L hν₀.le hν₁.le c) +
    pullWallOp L η hν₀ hν₁ c + axCLM L ν c.2.2.2.2

theorem analyticOnNhd_stokesPullOpOfCoeff (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) :
    AnalyticOnNhd ℝ (stokesPullOpOfCoeff L η hν₀ hν₁) univ := fun c _ ↦
  (((analyticAt_pullMainOp L η hν₀ hν₁ c).add
    (((divCLM L ν).analyticAt _).comp (analyticAt_pullJac L hν₀.le hν₁.le c))).add
    (analyticAt_pullWallOp L η hν₀ hν₁ c)).add
    (((axCLM L ν).analyticAt _).comp (analyticOnNhd_pullCoeff_hSq L ν c (mem_univ _)))

/-- Coefficient map `w ↦ (1/h, -h'/h², 1/N, h', h²)` on `LittleHolder L 2 ν` around `h₀`. -/
def coeffLow (L : ℝ) [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) (w : LittleHolder L 2 ν) : PullCoeff L ν :=
  let hL : 0 < L := Fact.out
  let mul2 := holderProfileMul (L := L) (k := 2) hν₀.le hν₁.le
  let mul1 := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let w2 : HolderProfile L 2 ν := littleToHolderCLM L 2 ν w
  let inv0 : HolderProfile L 2 ν :=
    holderProfileOfPositive hν₀.le hν₁.le (f := fun z ↦ (h₀ z)⁻¹)
      (contDiff_inv_of_pos h₀.val.property.1 (fun z ↦ hh₀ (z : AddCircle L)))
  let invH2 : HolderProfile L 2 ν :=
    mul2 inv0 (oneAddRpowHolder hν₀.le hν₁.le (-1 : ℝ) (mul2 inv0 (w2 - littleToHolderCLM L 2 ν (lowerAxialOrder hL hν₀.le hν₁.le h₀))))
  let a : HolderProfile L 1 ν := holderProfileLowerCLM hL 1 hν₀.le hν₁.le invH2
  let hp1 : HolderProfile L 1 ν := holderProfileDerivCLM L 1 ν w2
  let b : HolderProfile L 1 ν := -(mul1 a hp1)
  let d₀ : HolderProfile L 1 ν :=
    holderProfileDerivCLM L 1 ν (littleToHolderCLM L 2 ν (lowerAxialOrder hL hν₀.le hν₁.le h₀))
  let δ := mul1 (invBaseSqProfile hν₀ hν₁ h₀) (mul1 (hp1 - d₀) (hp1 + d₀))
  let nInv : HolderProfile L 1 ν :=
    mul1 (basePowProfile hν₀ hν₁ h₀ (-1 / 2 : ℝ)) (oneAddRpowHolder hν₀.le hν₁.le (-1 / 2 : ℝ) δ)
  let w1 : HolderProfile L 1 ν := holderProfileLowerCLM hL 1 hν₀.le hν₁.le w2
  let hSq : HolderProfile L 1 ν := mul1 w1 w1
  (a, b, nInv, hp1, hSq)

theorem analyticAt_coeffLow {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    AnalyticAt ℝ (coeffLow L hν₀ hν₁ h₀ hh₀)
      (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀) := by
  let hL : 0 < L := Fact.out
  let w₀ := lowerAxialOrder hL hν₀.le hν₁.le h₀
  let mul2 := holderProfileMul (L := L) (k := 2) hν₀.le hν₁.le
  let mul1 := holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le
  let wTo2 : LittleHolder L 2 ν →L[ℝ] HolderProfile L 2 ν := littleToHolderCLM L 2 ν
  let inv0 : HolderProfile L 2 ν :=
    holderProfileOfPositive hν₀.le hν₁.le (f := fun z ↦ (h₀ z)⁻¹)
      (contDiff_inv_of_pos h₀.val.property.1 (fun z ↦ hh₀ (z : AddCircle L)))
  let δInv : LittleHolder L 2 ν → HolderProfile L 2 ν := fun w ↦ mul2 inv0 (wTo2 w - wTo2 w₀)
  have hδInv : AnalyticAt ℝ δInv w₀ :=
    ((mul2 inv0).analyticAt _).comp ((wTo2.analyticAt w₀).sub analyticAt_const)
  have hδInv0 : δInv w₀ = 0 := by simp [δInv, w₀]
  have hPowInv : AnalyticAt ℝ (oneAddRpowHolder (L := L) (k := 2) hν₀.le hν₁.le (-1 : ℝ)) (δInv w₀) := by
    rw [hδInv0]
    exact oneAddRpowHolder_analyticOnNhd hν₀.le hν₁.le (-1) 0
      (Metric.mem_ball_self (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
        (one_le_holderMulScale L 2 hν₀.le hν₁.le))))
  have hInv2A : AnalyticAt ℝ (fun w ↦ mul2 inv0 (oneAddRpowHolder hν₀.le hν₁.le (-1 : ℝ) (δInv w))) w₀ :=
    ((mul2 inv0).analyticAt _).comp (hPowInv.comp hδInv)
  have haA : AnalyticAt ℝ (fun w ↦ (coeffLow L hν₀ hν₁ h₀ hh₀ w).1) w₀ :=
    ((holderProfileLowerCLM hL 1 hν₀.le hν₁.le).analyticAt _).comp hInv2A
  let hp1Lin : LittleHolder L 2 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileDerivCLM L 1 ν).comp wTo2
  have hhp1A : AnalyticAt ℝ hp1Lin w₀ := hp1Lin.analyticAt w₀
  have hbA : AnalyticAt ℝ (fun w ↦ -(mul1 (coeffLow L hν₀ hν₁ h₀ hh₀ w).1 (hp1Lin w))) w₀ :=
    ((mul1.analyticAt_bilinear _).comp (haA.prod hhp1A)).neg
  let d₀ := hp1Lin w₀
  let δN : LittleHolder L 2 ν → HolderProfile L 1 ν :=
    fun w ↦ mul1 (invBaseSqProfile hν₀ hν₁ h₀) (mul1 (hp1Lin w - d₀) (hp1Lin w + d₀))
  have hδN : AnalyticAt ℝ δN w₀ :=
    ((mul1 (invBaseSqProfile hν₀ hν₁ h₀)).analyticAt _).comp
      ((mul1.analyticAt_bilinear _).comp
        (((hhp1A.sub analyticAt_const).prod (hhp1A.add analyticAt_const))))
  have hδN0 : δN w₀ = 0 := by simp [δN, d₀]
  have hPowN : AnalyticAt ℝ (oneAddRpowHolder (L := L) (k := 1) hν₀.le hν₁.le (-1 / 2 : ℝ)) (δN w₀) := by
    rw [hδN0]
    exact oneAddRpowHolder_analyticOnNhd hν₀.le hν₁.le (-1 / 2 : ℝ) 0
      (Metric.mem_ball_self (inv_pos.mpr (lt_of_lt_of_le zero_lt_one
        (one_le_holderMulScale L 1 hν₀.le hν₁.le))))
  have hnInvA : AnalyticAt ℝ (fun w ↦ mul1 (basePowProfile hν₀ hν₁ h₀ (-1 / 2 : ℝ))
      (oneAddRpowHolder hν₀.le hν₁.le (-1 / 2 : ℝ) (δN w))) w₀ :=
    ((mul1 (basePowProfile hν₀ hν₁ h₀ (-1 / 2 : ℝ))).analyticAt _).comp (hPowN.comp hδN)
  let w1Lin : LittleHolder L 2 ν →L[ℝ] HolderProfile L 1 ν :=
    (holderProfileLowerCLM hL 1 hν₀.le hν₁.le).comp wTo2
  have hhSqA : AnalyticAt ℝ (fun w ↦ mul1 (w1Lin w) (w1Lin w)) w₀ :=
    (mul1.analyticAt_bilinear _).comp ((w1Lin.analyticAt w₀).prod (w1Lin.analyticAt w₀))
  exact haA.prod (hbA.prod (hnInvA.prod (hhp1A.prod hhSqA)))

/-- Pulled Stokes operator parameterized by `w : LittleHolder L 2 ν` around `lowerAxialOrder L ν h₀`. -/
def stokesPullOpLow (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) (w : LittleHolder L 2 ν) :
    StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  stokesPullOpOfCoeff L η hν₀ hν₁ (coeffLow L hν₀ hν₁ h₀ hh₀ w)

theorem analyticAt_stokesPullOpLow {L : ℝ} [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    AnalyticAt ℝ (stokesPullOpLow L η hν₀ hν₁ h₀ hh₀)
      (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h₀) :=
  (analyticOnNhd_stokesPullOpOfCoeff L η hν₀ hν₁ _ (mem_univ _)).comp
    (analyticAt_coeffLow hν₀ hν₁ h₀ hh₀)

/-- Pulled Stokes operator on `LittleHolder L 3 ν` around `h₀`, factored through `lowerAxialOrder`. -/
def stokesPullOpAt (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) (h : LittleHolder L 3 ν) :
    StokesPullDom L ν →L[ℝ] StokesPullCod L ν :=
  stokesPullOpLow L η hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)

theorem analyticAt_stokesPullOpAt {L : ℝ} [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    AnalyticAt ℝ (stokesPullOpAt L η hν₀ hν₁ h₀ hh₀) h₀ :=
  (analyticAt_stokesPullOpLow η hν₀ hν₁ h₀ hh₀).comp
    ((lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le).analyticAt h₀)

theorem coeffLow_eventuallyEq {L : ℝ} [Fact (0 < L)] {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (h₀ : LittleHolder L 3 ν) (hh₀ : ∀ z, 0 < h₀ z) :
    ∀ᶠ h in 𝓝 h₀, (∀ z, 0 < h z) ∧
      (let c := coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)
       (∀ z : ℝ, liftCircle L c.1 z = (liftCircle L h z)⁻¹) ∧
       (∀ z : ℝ, liftCircle L c.2.1 z = -(deriv (liftCircle L h) z / liftCircle L h z)) ∧
       (∀ z : ℝ, liftCircle L c.2.2.1 z = (normalFactor (liftCircle L h) z)⁻¹) ∧
       (∀ z : ℝ, liftCircle L c.2.2.2.1 z = deriv (liftCircle L h) z) ∧
       (∀ z : ℝ, liftCircle L c.2.2.2.2 z = (liftCircle L h z) ^ 2)) := by
  have hInvEv := invProfileAt_eventuallyEq hν₀ hν₁ h₀ hh₀
  have hNorEv := normFactorPowAt_eventuallyEq hν₀ hν₁ h₀ (-1 / 2 : ℝ)
  filter_upwards [hInvEv, hNorEv] with h hInv hNor
  refine ⟨hInv.1, ?_⟩
  have hC1Eq : (coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)).1 =
      holderProfileLowerCLM (Fact.out : 0 < L) 1 hν₀.le hν₁.le (invProfileAt hν₀ hν₁ h₀ hh₀ h) := by
    apply Subtype.ext; rfl
  have hC3Eq :
      (coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)).2.2.1 =
        normFactorPowAt hν₀ hν₁ h₀ (-1 / 2 : ℝ) h := by
    apply Subtype.ext; rfl
  have h1 : ∀ z : ℝ,
      liftCircle L
          (coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)).1 z =
        (liftCircle L h z)⁻¹ := fun z ↦ by
    rw [hC1Eq]
    change liftCircle L (invProfileAt hν₀ hν₁ h₀ hh₀ h) z = _
    exact hInv.2 (z : AddCircle L)
  have h4 : ∀ z : ℝ,
      liftCircle L
          (coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)).2.2.2.1
          z = deriv (liftCircle L h) z := fun z ↦ by
    change liftCircle L (holderProfileDerivCLM L 1 ν
        (littleToHolderCLM L 2 ν (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h))) z = _
    rw [liftCircle_holderProfileDerivCLM]
    rfl
  have h2 : ∀ z : ℝ,
      liftCircle L
          (coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)).2.1
          z = -(deriv (liftCircle L h) z / liftCircle L h z) := fun z ↦ by
    let c := coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)
    change liftCircle L (-(holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le c.1 c.2.2.2.1)) z = _
    change -liftCircle L (holderProfileMul (L := L) (k := 1) hν₀.le hν₁.le c.1 c.2.2.2.1) z = _
    dsimp only [liftCircle]
    rw [holderProfileMul_apply]
    change -(liftCircle L c.1 z * liftCircle L c.2.2.2.1 z) = _
    rw [h1 z, h4 z]
    dsimp only [liftCircle]
    ring
  have h3 : ∀ z : ℝ,
      liftCircle L
          (coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)).2.2.1
          z = (normalFactor (liftCircle L h) z)⁻¹ := fun z ↦ by
    rw [hC3Eq, hNor z]
    have hPow : (2 : ℝ) * (-1 / 2 : ℝ) = -1 := by ring
    rw [hPow, Real.rpow_neg_one]
  have h5 : ∀ z : ℝ,
      liftCircle L
          (coeffLow L hν₀ hν₁ h₀ hh₀ (lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le h)).2.2.2.2
          z = (liftCircle L h z) ^ 2 := fun z ↦ by
    dsimp only [coeffLow, liftCircle]
    rw [holderProfileMul_apply]
    change liftCircle L h z * liftCircle L h z = (liftCircle L h z) ^ 2
    ring
  exact ⟨h1, h2, h3, h4, h5⟩

private theorem tubeVel_add_zero {L : ℝ} {k : ℕ} {ν : ℝ} (a : TubeVel L k ν) :
    a + 0 = a :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ add_zero _))

private theorem tubeVel_zero_add' {L : ℝ} {k : ℕ} {ν : ℝ} (a : TubeVel L k ν) :
    0 + a = a :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ zero_add _))

private theorem tubePres_add_zero {L : ℝ} {k : ℕ} {ν : ℝ} (a : TubePres L k ν) :
    a + 0 = a :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ add_zero _))

private theorem tubePres_zero_add' {L : ℝ} {k : ℕ} {ν : ℝ} (a : TubePres L k ν) :
    0 + a = a :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ zero_add _))

private theorem stokesPullCod_sub_mom (L ν : ℝ) (x y : StokesPullCod L ν) :
    (x - y).mom = x.mom - y.mom := rfl
private theorem stokesPullCod_sub_div (L ν : ℝ) (x y : StokesPullCod L ν) :
    (x - y).div = x.div - y.div := rfl
private theorem stokesPullCod_sub_wall (L ν : ℝ) (x y : StokesPullCod L ν) :
    (x - y).wall = x.wall - y.wall := rfl
private theorem stokesPullCod_sub_ax (L ν : ℝ) (x y : StokesPullCod L ν) :
    (x - y).ax = x.ax - y.ax := rfl

private theorem pullWallTermOp_mom (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (i k : Fin 3) (wF : PullCoeff L ν → HolderProfile L 1 ν)
    (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (pullWallTermOp L η hν₀ hν₁ i k wF c x).mom = 0 :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ add_zero _))

private theorem pullWallTermOp_div (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (i k : Fin 3) (wF : PullCoeff L ν → HolderProfile L 1 ν)
    (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (pullWallTermOp L η hν₀ hν₁ i k wF c x).div = 0 :=
  Subtype.ext (Subtype.ext (funext fun _ ↦ add_zero _))

private theorem pullWallTermOp_ax (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (i k : Fin 3) (wF : PullCoeff L ν → HolderProfile L 1 ν)
    (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (pullWallTermOp L η hν₀ hν₁ i k wF c x).ax = 0 :=
  add_zero 0

private theorem pullWallOp_mom (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (pullWallOp L η hν₀ hν₁ c x).mom = 0 := by
  simp only [pullWallOp, sub_apply, add_apply, stokesPullCod_sub_mom, stokesPullCod_add_mom,
    pullWallTermOp_mom]
  refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
  change ((0 : CylinderHolder ν _) - 0 + 0 - 0) = 0
  rw [sub_zero, add_zero, sub_zero]

private theorem pullWallOp_div (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (pullWallOp L η hν₀ hν₁ c x).div = 0 := by
  simp only [pullWallOp, sub_apply, add_apply, stokesPullCod_sub_div, stokesPullCod_add_div,
    pullWallTermOp_div]
  refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
  change ((0 : CylinderHolder ν _) - 0 + 0 - 0) = 0
  rw [sub_zero, add_zero, sub_zero]

private theorem pullWallOp_ax (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (pullWallOp L η hν₀ hν₁ c x).ax = 0 := by
  simp only [pullWallOp, sub_apply, add_apply, stokesPullCod_sub_ax, stokesPullCod_add_ax,
    pullWallTermOp_ax]
  norm_num

private theorem pullWallTermOp_wall_0_fst (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (k : Fin 3) (wF : PullCoeff L ν → HolderProfile L 1 ν)
    (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (pullWallTermOp L η hν₀ hν₁ 0 k wF c x).wall.1 =
      wallMatTerm L hν₀ hν₁ η 0 k (wF c) (pullJac L hν₀.le hν₁.le c) x +
        wallPresTerm L hν₀ hν₁ 0 k (wF c) x := rfl

private theorem pullWallTermOp_wall_0_snd (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (k : Fin 3) (wF : PullCoeff L ν → HolderProfile L 1 ν)
    (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (pullWallTermOp L η hν₀ hν₁ 0 k wF c x).wall.2 = 0 :=
  Subtype.ext (funext fun _ ↦ add_zero 0)

private theorem pullWallTermOp_wall_2_fst (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (k : Fin 3) (wF : PullCoeff L ν → HolderProfile L 1 ν)
    (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (pullWallTermOp L η hν₀ hν₁ 2 k wF c x).wall.1 = 0 :=
  Subtype.ext (funext fun _ ↦ add_zero 0)

private theorem pullWallTermOp_wall_2_snd (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (k : Fin 3) (wF : PullCoeff L ν → HolderProfile L 1 ν)
    (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (pullWallTermOp L η hν₀ hν₁ 2 k wF c x).wall.2 =
      wallMatTerm L hν₀ hν₁ η 2 k (wF c) (pullJac L hν₀.le hν₁.le c) x +
        wallPresTerm L hν₀ hν₁ 2 k (wF c) x := rfl

theorem stokesPullOpOfCoeff_div_tubeVal (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) (x : StokesPullDom L ν)
    (y : ↥cylinderClosure) :
    tubeVal (stokesPullOpOfCoeff L η hν₀ hν₁ c x).div.1 y =
      divergenceOf ((tubeFDerivCLM L 1 ν Cartesian x.u.1 y).comp
        (radialDifferential (liftCircle L c.1 (y.1 2)) (liftCircle L c.2.1 (y.1 2)) y.1)) := by
  have hDiv : (stokesPullOpOfCoeff L η hν₀ hν₁ c x).div =
      divVal L ν (pullJac L hν₀.le hν₁.le c) x := by
    change (pullMainOp L η hν₀ hν₁ c x).div + (divCLM L ν (pullJac L hν₀.le hν₁.le c) x).div +
        (pullWallOp L η hν₀ hν₁ c x).div + (axCLM L ν c.2.2.2.2 x).div = _
    have hM : (pullMainOp L η hν₀ hν₁ c x).div = 0 := by
      simp only [pullMainOp, sub_apply, add_apply, smul_apply,
        stokesPullCod_sub_div, stokesPullCod_add_div, stokesPullCod_smul_div]
      have h1 : (lapUBilinCLM L ν (pullJac L hν₀.le hν₁.le c)
          (pullJac L hν₀.le hν₁.le c) x).div = 0 := rfl
      have h2 : (gradPCLM L ν (pullJac L hν₀.le hν₁.le c) x).div = 0 := rfl
      have h3 : (ellOpCLM L ν x).div = 0 := rfl
      rw [h1, h2, h3]
      refine Subtype.ext (Subtype.ext (funext fun j ↦ ?_))
      change (-η) • (0 : CylinderHolder ν _) + 0 - 0 = 0
      rw [smul_zero, zero_add, sub_zero]
    have hA : (axCLM L ν c.2.2.2.2 x).div = 0 := rfl
    rw [hM, pullWallOp_div, hA, tubePres_zero_add', tubePres_add_zero, tubePres_add_zero]
    rfl
  rw [hDiv]
  change tubeVal (tubeJetCompLeftCLM L 1 ν divergenceCLM
      (gradUTerm L ν (pullJac L hν₀.le hν₁.le c) x)) y = _
  rw [tubeVal_tubeJetCompLeftCLM]
  change divergenceOf (tubeVal (gradUTerm L ν (pullJac L hν₀.le hν₁.le c) x) y) = _
  dsimp only [gradUTerm]
  rw [tubeVal_tubeJet1BilinCLM (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
    (C := Cartesian →L[ℝ] Cartesian)]
  congr 1
  ext v i
  simp only [stokesCompCLM, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
  dsimp only [pullJac]
  rw [tubeDerivCLM_val, equivJacOfProfiles_val, tubeVal_invJacTube]

theorem stokesPullOpOfCoeff_ax_eq (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (stokesPullOpOfCoeff L η hν₀ hν₁ c x).ax =
      ∫ z in (0 : ℝ)..L, ∫ θ in (0 : ℝ)..2 * Real.pi, ∫ s in (0 : ℝ)..1,
        s * liftCircle L c.2.2.2.2 z *
          tubeVal x.u.1 ⟨WithLp.toLp 2 ![min 1 (max 0 s) * Real.cos θ,
            min 1 (max 0 s) * Real.sin θ, z], clampedCylPt_mem_cylinderClosure θ z s⟩ 2 := by
  change (pullMainOp L η hν₀ hν₁ c x).ax + (divCLM L ν (pullJac L hν₀.le hν₁.le c) x).ax +
      (pullWallOp L η hν₀ hν₁ c x).ax + (axCLM L ν c.2.2.2.2 x).ax = _
  have hM : (pullMainOp L η hν₀ hν₁ c x).ax = 0 := by
    change ((-η) * 0 + 0 - 0 : ℝ) = 0; ring
  have hD : (divCLM L ν (pullJac L hν₀.le hν₁.le c) x).ax = 0 := rfl
  rw [hM, hD, pullWallOp_ax, zero_add, zero_add, zero_add]
  rfl

theorem stokesPullOpOfCoeff_wall_eval (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) (x : StokesPullDom L ν) (z : ℝ) :
    let y : ↥cylinderClosure := ⟨cylWallPt 1 z, cylWallPt_mem_cylinderClosure zero_le_one le_rfl⟩
    let M : Cartesian →L[ℝ] Cartesian := (tubeFDerivCLM L 1 ν Cartesian x.u.1 y).comp
      (radialDifferential (liftCircle L c.1 z) (liftCircle L c.2.1 z) (cylWallPt 1 z))
    let q : ℝ := tubeVal x.p.1 y
    (liftCircle L (stokesPullOpOfCoeff L η hν₀ hν₁ c x).wall.1 z =
      liftCircle L c.2.2.1 z * stress η q M (EuclideanSpace.single 0 1) 0 -
        (liftCircle L c.2.2.1 z * liftCircle L c.2.2.2.1 z) *
          stress η q M (EuclideanSpace.single 2 1) 0) ∧
    (liftCircle L (stokesPullOpOfCoeff L η hν₀ hν₁ c x).wall.2 z =
      liftCircle L c.2.2.1 z * stress η q M (EuclideanSpace.single 0 1) 2 -
        (liftCircle L c.2.2.1 z * liftCircle L c.2.2.2.1 z) *
          stress η q M (EuclideanSpace.single 2 1) 2) := by
  intro y M q
  have hW : (stokesPullOpOfCoeff L η hν₀ hν₁ c x).wall = (pullWallOp L η hν₀ hν₁ c x).wall := by
    change (pullMainOp L η hν₀ hν₁ c x).wall + (divCLM L ν (pullJac L hν₀.le hν₁.le c) x).wall +
        (pullWallOp L η hν₀ hν₁ c x).wall + (axCLM L ν c.2.2.2.2 x).wall = _
    have hM : (pullMainOp L η hν₀ hν₁ c x).wall = 0 :=
      Prod.ext (Subtype.ext (funext fun _ ↦ by change ((-η) * 0 + 0 - 0 : ℝ) = 0; norm_num))
        (Subtype.ext (funext fun _ ↦ by change ((-η) * 0 + 0 - 0 : ℝ) = 0; norm_num))
    have hD : (divCLM L ν (pullJac L hν₀.le hν₁.le c) x).wall = 0 := rfl
    have hA : (axCLM L ν c.2.2.2.2 x).wall = 0 := rfl
    rw [hM, hD, hA, zero_add, zero_add, add_zero]
  have hG : tubeVal (gradUTerm L ν (pullJac L hν₀.le hν₁.le c) x) y = M := by
    dsimp only [gradUTerm]
    rw [tubeVal_tubeJet1BilinCLM (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] Cartesian)]
    ext v i
    simp only [stokesCompCLM, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
    dsimp only [pullJac]
    rw [tubeDerivCLM_val, equivJacOfProfiles_val, tubeVal_invJacTube]
    rfl
  have hTerm (i k : Fin 3) (w : HolderProfile L 1 ν) :
      liftCircle L (wallMatTerm L hν₀ hν₁ η i k w (pullJac L hν₀.le hν₁.le c) x +
          wallPresTerm L hν₀ hν₁ i k w x) z =
        liftCircle L w z * stress η q M (EuclideanSpace.single k 1) i := by
    change liftCircle L (wallMatTerm L hν₀ hν₁ η i k w (pullJac L hν₀.le hν₁.le c) x) z +
        liftCircle L (wallPresTerm L hν₀ hν₁ i k w x) z = _
    dsimp only [wallMatTerm, wallPresTerm, liftCircle]
    rw [holderProfileMul_apply, holderProfileMul_apply]
    change liftCircle L w z * liftCircle L
          (tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressMatColCLM η k))
            (gradUTerm L ν (pullJac L hν₀.le hν₁.le c) x)) z +
        liftCircle L w z * liftCircle L
          (tubeLineComponent1CLM L hν₀.le hν₁.le ((coordCLM i).comp (stressPresColCLM k))
            x.p.1) z = _
    rw [tubeLineComponent1CLM_apply, tubeLineComponent1CLM_apply]
    change liftCircle L w z * stressMatColCLM η k
        (tubeVal (gradUTerm L ν (pullJac L hν₀.le hν₁.le c) x) y) i +
        liftCircle L w z * stressPresColCLM k (tubeVal x.p.1 y) i = _
    rw [hG, ← mul_add, stress_eq_mat_add_pres η q M k]
    rfl
  rw [hW]
  have hNAx : liftCircle L (pullNAx L hν₀.le hν₁.le c) z =
      liftCircle L c.2.2.1 z * liftCircle L c.2.2.2.1 z := by
    dsimp only [pullNAx, liftCircle]; rw [holderProfileMul_apply]
  have hWallEq : (pullWallOp L η hν₀ hν₁ c x).wall =
      (pullWallTermOp L η hν₀ hν₁ 0 0 (fun p ↦ p.2.2.1) c x).wall -
      (pullWallTermOp L η hν₀ hν₁ 0 2 (pullNAx L hν₀.le hν₁.le) c x).wall +
      (pullWallTermOp L η hν₀ hν₁ 2 0 (fun p ↦ p.2.2.1) c x).wall -
      (pullWallTermOp L η hν₀ hν₁ 2 2 (pullNAx L hν₀.le hν₁.le) c x).wall := by
    simp only [pullWallOp, sub_apply, add_apply, stokesPullCod_sub_wall, stokesPullCod_add_wall]
  rw [hWallEq]
  constructor
  · change liftCircle L ((pullWallTermOp L η hν₀ hν₁ 0 0 (fun p ↦ p.2.2.1) c x).wall.1 -
        (pullWallTermOp L η hν₀ hν₁ 0 2 (pullNAx L hν₀.le hν₁.le) c x).wall.1 +
        (pullWallTermOp L η hν₀ hν₁ 2 0 (fun p ↦ p.2.2.1) c x).wall.1 -
        (pullWallTermOp L η hν₀ hν₁ 2 2 (pullNAx L hν₀.le hν₁.le) c x).wall.1) z = _
    rw [pullWallTermOp_wall_0_fst, pullWallTermOp_wall_0_fst,
      pullWallTermOp_wall_2_fst, pullWallTermOp_wall_2_fst, add_zero, sub_zero]
    change liftCircle L (wallMatTerm L hν₀ hν₁ η 0 0 c.2.2.1 (pullJac L hν₀.le hν₁.le c) x +
          wallPresTerm L hν₀ hν₁ 0 0 c.2.2.1 x) z -
        liftCircle L (wallMatTerm L hν₀ hν₁ η 0 2 (pullNAx L hν₀.le hν₁.le c)
          (pullJac L hν₀.le hν₁.le c) x +
          wallPresTerm L hν₀ hν₁ 0 2 (pullNAx L hν₀.le hν₁.le c) x) z = _
    rw [hTerm 0 0 c.2.2.1, hTerm 0 2 (pullNAx L hν₀.le hν₁.le c), hNAx]
  · change liftCircle L ((pullWallTermOp L η hν₀ hν₁ 0 0 (fun p ↦ p.2.2.1) c x).wall.2 -
        (pullWallTermOp L η hν₀ hν₁ 0 2 (pullNAx L hν₀.le hν₁.le) c x).wall.2 +
        (pullWallTermOp L η hν₀ hν₁ 2 0 (fun p ↦ p.2.2.1) c x).wall.2 -
        (pullWallTermOp L η hν₀ hν₁ 2 2 (pullNAx L hν₀.le hν₁.le) c x).wall.2) z = _
    rw [pullWallTermOp_wall_0_snd, pullWallTermOp_wall_0_snd,
      pullWallTermOp_wall_2_snd, pullWallTermOp_wall_2_snd, sub_zero, zero_add]
    change liftCircle L (wallMatTerm L hν₀ hν₁ η 2 0 c.2.2.1 (pullJac L hν₀.le hν₁.le c) x +
          wallPresTerm L hν₀ hν₁ 2 0 c.2.2.1 x) z -
        liftCircle L (wallMatTerm L hν₀ hν₁ η 2 2 (pullNAx L hν₀.le hν₁.le c)
          (pullJac L hν₀.le hν₁.le c) x +
          wallPresTerm L hν₀ hν₁ 2 2 (pullNAx L hν₀.le hν₁.le c) x) z = _
    rw [hTerm 2 0 c.2.2.1, hTerm 2 2 (pullNAx L hν₀.le hν₁.le c), hNAx]

private theorem gradUTerm_fderiv_eq (L : ℝ) [Fact (0 < L)] {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) (x : StokesPullDom L ν)
    {y : Cartesian} (hy : y ∈ cylinderTube) :
    let yc : ↥cylinderClosure := ⟨y, subset_cylinderClosure_of_mem_tube hy⟩
    let J : Cartesian → Cartesian →L[ℝ] Cartesian := fun z ↦
      radialDifferential (liftCircle L c.1 (z 2)) (liftCircle L c.2.1 (z 2)) z
    let Gfn : Cartesian → (Cartesian →L[ℝ] Cartesian) := fun z ↦
      if hz : z ∈ cylinderClosure then
        (tubeFDerivCLM L 1 ν Cartesian x.u.1 ⟨z, hz⟩).comp (J z)
      else 0
    fderiv ℝ Gfn y =
      tubeFDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian)
        (gradUTerm L ν (pullJac L hν₀.le hν₁.le c) x) yc := by
  intro yc J Gfn
  let gTerm := gradUTerm L ν (pullJac L hν₀.le hν₁.le c) x
  have hEqG : (tubeValueCLM L 1 ν (Cartesian →L[ℝ] Cartesian) gTerm).toCartesian =ᶠ[𝓝 y] Gfn := by
    filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
    have hzc : z ∈ cylinderClosure := subset_cylinderClosure_of_mem_tube hz
    rw [CylinderHolder.toCartesian_apply_mem _ hzc, tubeValueCLM_apply]
    simp only [Gfn, hzc, ↓reduceDIte, gTerm, gradUTerm]
    rw [tubeVal_tubeJet1BilinCLM (A := Cartesian →L[ℝ] Cartesian) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] Cartesian)]
    ext v i
    simp only [stokesCompCLM, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply]
    dsimp only [pullJac]
    rw [tubeDerivCLM_val, equivJacOfProfiles_val, tubeVal_invJacTube]
  have hU0 : HasFDerivAt (tubeValueCLM L 1 ν (Cartesian →L[ℝ] Cartesian) gTerm).toCartesian
      (tubeFDerivCLM L 0 ν (Cartesian →L[ℝ] Cartesian) gTerm yc) y := by
    have hD := gTerm.2.1 ⟨0, by decide⟩ y hy
    have hEq1 : (tubeValueCLM L 1 ν (Cartesian →L[ℝ] Cartesian) gTerm).toCartesian =ᶠ[𝓝 y]
        (continuousMultilinearCurryFin0 ℝ Cartesian (Cartesian →L[ℝ] Cartesian)) ∘
          (gTerm.1 (⟨0, by decide⟩ : Fin 1).castSucc).toCartesian := by
      filter_upwards [isOpen_cylinderTube.mem_nhds hy] with z hz
      have hzc := subset_cylinderClosure_of_mem_tube hz
      rw [Function.comp_apply, CylinderHolder.toCartesian_apply_mem _ hzc,
        CylinderHolder.toCartesian_apply_mem _ hzc, tubeValueCLM_apply,
        continuousMultilinearCurryFin0_apply, tubeVal]
      exact congrArg _ (Subsingleton.elim _ _)
    refine (((continuousMultilinearCurryFin0 ℝ Cartesian
        (Cartesian →L[ℝ] Cartesian)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp
        y hD).congr_of_eventuallyEq hEq1).congr_fderiv ?_
    ext w v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, continuousMultilinearCurryFin0_apply,
      CylinderHolder.toCartesian_apply_mem _ (subset_cylinderClosure_of_mem_tube hy),
      continuousMultilinearCurryLeftEquiv_apply, tubeFDerivCLM_apply]
    rfl
  exact (hU0.congr_of_eventuallyEq hEqG.symm).fderiv

private theorem stokesPullOpOfCoeff_mom_eq (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) (x : StokesPullDom L ν) :
    (stokesPullOpOfCoeff L η hν₀ hν₁ c x).mom =
      ((-η) • lapUVal L ν (pullJac L hν₀.le hν₁.le c) (pullJac L hν₀.le hν₁.le c) x +
        gradPVal L ν (pullJac L hν₀.le hν₁.le c) x - ellVal L ν x) := by
  change (pullMainOp L η hν₀ hν₁ c x).mom + (divCLM L ν (pullJac L hν₀.le hν₁.le c) x).mom +
      (pullWallOp L η hν₀ hν₁ c x).mom + (axCLM L ν c.2.2.2.2 x).mom = _
  have hD : (divCLM L ν (pullJac L hν₀.le hν₁.le c) x).mom = 0 := rfl
  have hA : (axCLM L ν c.2.2.2.2 x).mom = 0 := rfl
  rw [hD, pullWallOp_mom, hA, tubeVel_add_zero, tubeVel_add_zero, tubeVel_add_zero]
  rfl

private theorem lapCompTraceCLM_apply (M : Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
    (J : Cartesian →L[ℝ] Cartesian) :
    lapCompTraceCLM M J =
      ∑ i : Fin 3, (M (J (EuclideanSpace.single i 1))) (EuclideanSpace.single i 1) := by
  dsimp only [lapCompTraceCLM, lapCompTraceOuterMap, lapCompTraceOp, lapCompTraceInnerMap,
    LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  rfl

private theorem gradVecCLM_apply (φ : Cartesian →L[ℝ] ℝ) :
    gradVecCLM φ = WithLp.toLp 2 ![φ (EuclideanSpace.single 0 1),
      φ (EuclideanSpace.single 1 1), φ (EuclideanSpace.single 2 1)] := by
  dsimp only [gradVecCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]

theorem stokesPullOpOfCoeff_mom_tubeVal (L : ℝ) [Fact (0 < L)] (η : ℝ) {ν : ℝ}
    (hν₀ : 0 < ν) (hν₁ : ν < 1) (c : PullCoeff L ν) (x : StokesPullDom L ν)
    {y : Cartesian} (hy : y ∈ cylinderTube) :
    let yc : ↥cylinderClosure := ⟨y, subset_cylinderClosure_of_mem_tube hy⟩
    let J : Cartesian → Cartesian →L[ℝ] Cartesian := fun z ↦
      radialDifferential (liftCircle L c.1 (z 2)) (liftCircle L c.2.1 (z 2)) z
    let Gfn : Cartesian → (Cartesian →L[ℝ] Cartesian) := fun z ↦
      if hz : z ∈ cylinderClosure then
        (tubeFDerivCLM L 1 ν Cartesian x.u.1 ⟨z, hz⟩).comp (J z)
      else 0
    let gradP : Cartesian := WithLp.toLp 2
      ![(tubeFDerivCLM L 0 ν ℝ x.p.1 yc) (J y (EuclideanSpace.single 0 1)),
        (tubeFDerivCLM L 0 ν ℝ x.p.1 yc) (J y (EuclideanSpace.single 1 1)),
        (tubeFDerivCLM L 0 ν ℝ x.p.1 yc) (J y (EuclideanSpace.single 2 1))]
    tubeVal (stokesPullOpOfCoeff L η hν₀ hν₁ c x).mom.1 yc =
      (-η) • (∑ i : Fin 3, (fderiv ℝ Gfn y (J y (EuclideanSpace.single i 1)))
          (EuclideanSpace.single i 1)) +
        gradP - x.ell • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  intro yc J Gfn gradP
  have hMomVal : tubeVal (stokesPullOpOfCoeff L η hν₀ hν₁ c x).mom.1 yc =
      (-η) • tubeVal (lapUTuple L ν (pullJac L hν₀.le hν₁.le c)
          (pullJac L hν₀.le hν₁.le c) x) yc +
        tubeVal (gradPTuple L ν (pullJac L hν₀.le hν₁.le c) x) yc -
        tubeVal (x.ell • tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) yc :=
    congrArg (fun z : TubeVel L 0 ν ↦ tubeVal z.1 yc)
      (stokesPullOpOfCoeff_mom_eq L η hν₀ hν₁ c x)
  rw [hMomVal]
  dsimp only [lapUTuple, gradPTuple]
  rw [tubeVal_tubeJet0BilinCLM (A := Cartesian →L[ℝ] Cartesian →L[ℝ] Cartesian)
      (B := Cartesian →L[ℝ] Cartesian) (C := Cartesian),
    tubeVal_tubeJetCompLeftCLM,
    tubeVal_tubeJet0BilinCLM (A := Cartesian →L[ℝ] ℝ) (B := Cartesian →L[ℝ] Cartesian)
      (C := Cartesian →L[ℝ] ℝ)]
  have hJ : tubeVal (tubeDropCLM L 0 ν (Cartesian →L[ℝ] Cartesian)
      (pullJac L hν₀.le hν₁.le c).val) yc = J y := by
    dsimp only [pullJac]
    change tubeVal (equivJacOfProfiles L hν₀.le hν₁.le c.1 c.2.1).val yc = _
    rw [equivJacOfProfiles_val, tubeVal_invJacTube]
  have hEll : tubeVal (x.ell • tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) yc =
      x.ell • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    change x.ell • tubeVal (tubeJet0Const L ν (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) yc = _
    rw [tubeVal_tubeJet0Const]
  rw [hJ, hEll, lapCompTraceCLM_apply, gradVecCLM_apply]
  dsimp only [yc, gradP]
  simp only [stokesCompScalarCLM, ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply,
    tubeDerivCLM_val, ← gradUTerm_fderiv_eq L hν₀ hν₁ c x hy]
  rfl

end PulledStokes

end DropFormation.Manuscript.S07.Lemma03PeriodicCylinder
