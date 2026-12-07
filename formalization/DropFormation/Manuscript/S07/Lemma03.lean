import DropFormation.Manuscript.AppA.Lemma05
import DropFormation.Manuscript.S07.Lemma03HalfPlaneParametrix
import DropFormation.Manuscript.AppA.Lemma05TubeCover
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.S07.Lemma02Core
import DropFormation.Manuscript.S07.Lemma03EvolutionContinuation
import DropFormation.Manuscript.S07.Lemma03PeriodicMobility
import DropFormation.Manuscript.S07.Lemma03Statement

/-!
# Proof of Lemma 7.3 (`evo:mrem`)

Proves `Lemma03Statement.statement` from `AppA.Lemma05Statement.statement`
together with the half-plane parametrix remainder decomposition (`HalfPlaneParametrixHypothesis`),
using:
- `Prop01GraphVelocityAnalytic` & `Lemma02.of_inputs` for existence and analyticity of the
  canonical Dirichlet-to-Neumann graph velocity `G`,
- `Lemma03PeriodicMobility.linearizedStokesMobility` for uniqueness of `G`, differentiability of any
  `G'` satisfying `RepresentsStokesGraphVelocity`, the exact decomposition
  `DG'(h₀) v = DG_stokes v - u₀_z * ∂_z v`, and the linearized Stokes boundary value problem for
  `DG_stokes`,
- `Lemma03EvolutionContinuation.exists_unique_linearEvolution_of_principal_decomposition` for the
  linear parabolic evolution estimate and unique mild/strong continuation on `[0, Tmax]`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.S07.Lemma03

open AppA.Lemma05Statement
open Lemma02Statement Lemma03CylinderSpaces Lemma03EvolutionContinuation
open Lemma03HilbertCommutator Lemma03HolderProduct Lemma03PeriodicCylinder
open Lemma03PeriodicMobility Lemma03Statement Prop01AxialDerivative

noncomputable section

/-- Half-plane parametrix remainder decomposition hypothesis for any linearized Stokes operator
`DG : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν` satisfying the `IsLinearizedStokesTrace`
Stokes PDE data around a positive profile `h₀ : LittleHolder L 3 ν`. -/
def HalfPlaneParametrixHypothesis : Prop :=
  ∀ {L : ℝ} [Fact (0 < L)] {η : ℝ} (_hη : 0 < η) (γ : ℝ) (_hγ : 0 < γ)
    {ν : ℝ} (hν₀ : 0 < ν) (hν₁ : ν < 1)
    {h₀ : LittleHolder L 3 ν} (_hh₀ : ∀ z : AddCircle L, 0 < (h₀ : AddCircle L → ℝ) z)
    {DG : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν},
    (∃ C_data ≥ 0, ∀ v : LittleHolder L 3 ν,
      ∃ (u₁ : Velocity L) (p₁ : Pressure L) (ℓ₁ : ℝ)
        (f : Velocity L) (d : Pressure L) (b_low : PeriodicSpace L → Cartesian) (c : ℝ),
        HasClosedTubeHolder L h₀ 2 ν u₁ ∧
        HasClosedTubeHolder L h₀ 1 ν p₁ ∧
        HasClosedTubeHolder L h₀ 0 ν f ∧
        HasClosedTubeHolder L h₀ 1 ν d ∧
        HasWallHolder L h₀ 1 ν b_low ∧
        VelocityO2EquivariantOn (closure (tube h₀)) f ∧
        ScalarO2InvariantOn (closure (tube h₀)) d ∧
        VelocityO2EquivariantOn (surface h₀) b_low ∧
        closedTubeHolderNorm L h₀ 0 ν f ≤
          C_data * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ ∧
        closedTubeHolderNorm L h₀ 1 ν d ≤
          C_data * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ ∧
        wallHolderNorm L h₀ 1 ν b_low ≤
          C_data * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ ∧
        |c| ≤ C_data * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ ∧
        IsAugmentedStokesSolution η h₀ f d
          (b_low + fun q : PeriodicSpace L ↦ Quotient.liftOn q.2
            (fun z ↦ (γ * deriv (deriv (liftCircle L v)) z /
                AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀) z ^ 3) •
              outwardNormal h₀ q.1 z)
            (fun a b hab ↦ by
              obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.leftRel_apply.mp hab)
              have hba : b = a + (m : ℝ) * L := by
                have : (m : ℝ) * L = -a + b := by simpa [zsmul_eq_mul] using hm
                linarith
              have hDv : Function.Periodic (deriv (liftCircle L v)) L := fun t ↦ by
                have hS : (fun s ↦ liftCircle L v (s + L)) = liftCircle L v :=
                  funext (liftCircle_periodic _)
                simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
              have hD2v : Function.Periodic (deriv (deriv (liftCircle L v))) L := fun t ↦ by
                have hS : (fun s ↦ deriv (liftCircle L v) (s + L)) = deriv (liftCircle L v) :=
                  funext hDv
                simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
              have hDh₀ : Function.Periodic (deriv (liftCircle L h₀)) L := fun t ↦ by
                have hS : (fun s ↦ liftCircle L h₀ (s + L)) = liftCircle L h₀ :=
                  funext (liftCircle_periodic _)
                simpa only [deriv_comp_add_const] using congrFun (congrArg deriv hS) t
              have hPerN : Function.Periodic (AppC.Prop01GraphBoundary.normalFactor (liftCircle L h₀)) L :=
                fun t ↦ by simp [AppC.Prop01GraphBoundary.normalFactor, hDh₀ t]
              have h1 := hD2v.zsmul m a
              have h2 := hPerN.zsmul m a
              have h3 := (outwardNormal_periodic h₀ q.1).zsmul m a
              rw [zsmul_eq_mul] at h1 h2 h3
              rw [hba, h1, h2, h3]))
          c u₁ p₁ ℓ₁ ∧
        ∀ z : ℝ, liftCircle L (DG v) z = kinematicVelocity h₀ u₁ z) →
    ∃ (a₀ : LittleHolder L 2 ν) (rem_hp : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν),
      (∀ z : AddCircle L, 0 < (a₀ : AddCircle L → ℝ) z) ∧
      (∀ v : LittleHolder L 3 ν,
        DG v = littleHolderMul hν₀.le hν₁.le a₀ (negAbsDCLM L 2 hν₀ hν₁ v) + rem_hp v) ∧
      (∀ ε > 0, ∃ Cε ≥ 0, ∀ v : LittleHolder L 3 ν,
        ‖rem_hp v‖ ≤ ε * ‖v‖ + Cε * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖)

/-- The local statement of A.5 supplies the half-plane decomposition used
by the graph evolution lemma. -/
theorem halfPlaneParametrixHypothesis_of_local
    (hLocal : AppA.Lemma05Statement.localStatement) : HalfPlaneParametrixHypothesis := by
  intro L instL η hη γ hγ ν hν₀ hν₁ h₀ hp DG hData
  have hDG : Lemma03HalfPlaneParametrix.IsLinearizedStokesTrace η γ hν₀ hν₁ h₀ DG := by
    obtain ⟨C, hC, hBound⟩ := hData
    refine ⟨C, hC, fun v => ?_⟩
    obtain ⟨u, p, ℓ, f, d, b, c, hu, hp₁, hf, hd, hb, hfO, hdO, hbO, hfB, hdB, hbB,
      hc, hSol, hKin⟩ := hBound v
    exact ⟨u, p, ℓ, f, d, b, c, hSol, hu, hp₁, hf, hfO, hfB, hd, hdO, hdB, hb, hbO, hbB, hc, hKin⟩
  let a := Lemma03HalfPlaneParametrix.leadingCoeffProfile L η γ hν₀ hν₁ h₀
  let P := Lemma03HalfPlaneParametrix.principalStokesOperator L η γ hν₀ hν₁ h₀
  obtain ⟨c, hc, hA⟩ := Lemma03HalfPlaneParametrix.leadingCoeffProfile_pos hη hγ hν₀ hν₁ h₀
  refine ⟨a, DG - P, fun z => hc.trans_le (hA z), ?_,
    Lemma03HalfPlaneParametrix.remainder_bound_of_localStatement hη hγ hν₀ hν₁ hLocal h₀ hp hDG⟩
  intro v
  change DG v = P v + (DG v - P v)
  abel

/-- Assembly of Lemma 7.3 (`Lemma03Statement.statement`) from `AppA.Lemma05Statement.statement`
and the half-plane parametrix remainder decomposition (`HalfPlaneParametrixHypothesis`). -/
theorem of_parametrix (h5 : AppA.Lemma05Statement.statement)
    (hParam : HalfPlaneParametrixHypothesis) : Lemma03Statement.statement := by
  intro L _ η γ hη hγ ν hν₀ hν₁
  let hL2 : Lemma02Statement.statement := Lemma02.of_inputs h5
  refine ⟨Prop01GraphVelocityAnalytic.stokesGraphVelocity hL2 hη hν₀ hν₁ γ,
    Prop01GraphVelocityAnalytic.represents_stokesGraphVelocity hL2 hη hν₀ hν₁ γ, ?_⟩
  intro G' hRep h₀ hh₀
  obtain ⟨u₀_z, DG_stokes, hFDerivEq, hStokesData⟩ :=
    linearizedStokesMobility h5 hη γ hν₀ hν₁ hRep hh₀
  obtain ⟨a₀, rem_hp, ha₀_pos, hDG_decomp, hRem_hp⟩ :=
    hParam hη γ hγ hν₀ hν₁ hh₀ hStokesData
  intro q hq b₀ Tmax hTmax
  let A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν :=
    q • fderiv ℝ G' h₀ + b₀ • axialDerivative
  let a_prof : LittleHolder L 2 ν := q • a₀
  have ha_pos : ∀ z : AddCircle L, 0 < (a_prof : AddCircle L → ℝ) z := fun z ↦
    mul_pos hq (ha₀_pos z)
  let b_prof : LittleHolder L 2 ν :=
    constLittleHolder (Fact.out : 0 < L) hν₀.le hν₁.le 2 b₀ - q • u₀_z
  let rem : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν := q • rem_hp
  have hDecomp : ∀ v : LittleHolder L 3 ν,
      A v = littleHolderMul hν₀.le hν₁.le a_prof (negAbsDCLM L 2 hν₀ hν₁ v) +
        littleHolderMul hν₀.le hν₁.le b_prof (axialDerivative v) + rem v := by
    intro v
    apply Subtype.ext; apply Subtype.ext; funext z
    have h1 := congrArg (fun f : LittleHolder L 2 ν ↦ f z) (hFDerivEq v)
    have h2 := congrArg (fun f : LittleHolder L 2 ν ↦ f z) (hDG_decomp v)
    have hA : (A v) z = q * (fderiv ℝ G' h₀ v) z + b₀ * (axialDerivative v) z := rfl
    have hAddR : (littleHolderMul hν₀.le hν₁.le a_prof (negAbsDCLM L 2 hν₀ hν₁ v) +
          littleHolderMul hν₀.le hν₁.le b_prof (axialDerivative v) + rem v) z =
        (q * a₀ z) * (negAbsDCLM L 2 hν₀ hν₁ v) z +
          ((constLittleHolder (Fact.out : 0 < L) hν₀.le hν₁.le 2 b₀) z - q * u₀_z z) *
            (axialDerivative v) z + q * (rem_hp v) z := rfl
    have hSub1 : (DG_stokes v - littleHolderMul hν₀.le hν₁.le u₀_z (axialDerivative v)) z =
        (DG_stokes v) z - u₀_z z * (axialDerivative v) z := rfl
    have hAdd2 : (littleHolderMul hν₀.le hν₁.le a₀ (negAbsDCLM L 2 hν₀ hν₁ v) + rem_hp v) z =
        a₀ z * (negAbsDCLM L 2 hν₀ hν₁ v) z + (rem_hp v) z := rfl
    rw [hA, hAddR, constLittleHolder_apply, h1, hSub1, h2, hAdd2]
    ring
  have hRem : ∀ ε : ℝ, 0 < ε → ∃ Cε : ℝ, 0 ≤ Cε ∧ ∀ v : LittleHolder L 3 ν,
      ‖rem v‖ ≤ ε * ‖v‖ + Cε * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ := by
    intro ε hε
    obtain ⟨Cε', hCε'0, hBd'⟩ := hRem_hp (ε / q) (div_pos hε hq)
    refine ⟨q * Cε', mul_nonneg hq.le hCε'0, fun v ↦ ?_⟩
    change ‖q • rem_hp v‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hq]
    calc q * ‖rem_hp v‖
        ≤ q * ((ε / q) * ‖v‖ + Cε' * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖) :=
          mul_le_mul_of_nonneg_left (hBd' v) hq.le
      _ = ε * ‖v‖ + (q * Cε') * ‖lowerAxialOrder (Fact.out : 0 < L) hν₀.le hν₁.le v‖ := by
          field_simp [hq.ne']
  exact exists_unique_linearEvolution_of_principal_decomposition hν₀ hν₁
    A a_prof b_prof ha_pos rem hDecomp hRem Tmax hTmax


/-- The local traction estimate of A.5 implies the exact evolution statement. -/
theorem of_localStatement (hLocal : AppA.Lemma05Statement.localStatement) :
    Lemma03Statement.statement :=
  of_parametrix ⟨AppA.Lemma05TubeCover.tubeStatement_of_local hLocal, hLocal⟩
    (halfPlaneParametrixHypothesis_of_local hLocal)

/-- Lemma 7.3 on continuous maximal regularity. -/
theorem result : Lemma03Statement.statement :=
  of_localStatement AppA.Lemma05.result.2

end

end DropFormation.Manuscript.S07.Lemma03
