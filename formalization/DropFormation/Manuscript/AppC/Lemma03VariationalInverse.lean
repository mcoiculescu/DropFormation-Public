import DropFormation.Manuscript.AppC.Lemma03MixedEstimate
import DropFormation.Manuscript.AppC.Lemma03PhysicalStrainSpace
import DropFormation.Manuscript.S07.Lemma02Variational

/-!
# The variational solve on the closed physical strain space

Lift the divergence, solve on the solenoidal strain space, and recover the
pressure from the residual. Every strain in the Hilbert space is represented
by an actual weak velocity.
-/

namespace DropFormation.Manuscript.AppC.Lemma03VariationalInverse

open MeasureTheory Set
open AppA.Lemma02ZeroTrace (ScalarLp divergenceLp)
open Lemma03MixedEstimate Lemma03PhysicalStrainSpace Lemma03StrainRange
open S07.Lemma02Variational (CoerciveOnKernel solve solve_spec)
open scoped InnerProductSpace

noncomputable section

variable {Ω : Set Cartesian} {K : Constraint Ω}

def energyStrain (v : EnergyRep Ω K) : strainSubmodule Ω K :=
  ⟨strainCoordinates Ω v.gradient, ⟨v, rfl⟩⟩

def energyDivergence (Ω : Set Cartesian) (K : Constraint Ω) : strainSubmodule Ω K →L[ℝ] ScalarLp Ω :=
  (strainDivergence Ω).comp (strainSubmodule Ω K).subtypeL

theorem energyDivergence_energyStrain (v : EnergyRep Ω K) :
    energyDivergence Ω K (energyStrain v) = divergenceLp Ω v.gradient :=
  strainDivergence_strainCoordinates Ω v.gradient

/-- Solve the mixed traction equation on the physical strain space from
its bounded divergence lift and compatible bounded load. -/
theorem exists_mixed_solution (hClosed : IsClosed (strainSubmodule Ω K : Set (StrainLp Ω)))
    (E : ScalarLp Ω →L[ℝ] strainSubmodule Ω K)
    (hE : Function.RightInverse E (energyDivergence Ω K))
    (L : strainSubmodule Ω K →L[ℝ] ℝ) (d : ScalarLp Ω) :
    ∃ u : EnergyRep Ω K, ∃ p : ScalarLp Ω,
      divergenceLp Ω u.gradient = d ∧
        ∀ v : EnergyRep Ω K,
          2 * ⟪strainCoordinates Ω u.gradient, strainCoordinates Ω v.gradient⟫_ℝ -
            ⟪p, divergenceLp Ω v.gradient⟫_ℝ = L (energyStrain v) := by
  let : CompleteSpace (strainSubmodule Ω K) := hClosed.completeSpace_coe
  let V := strainSubmodule Ω K
  let a : V →L[ℝ] V →L[ℝ] ℝ := strainForm
  let B := energyDivergence Ω K
  have hCoercive : CoerciveOnKernel a B :=
    ⟨2, by norm_num, fun v _ => (strainForm_quadratic v).symm.le⟩
  let w := solve a B E hCoercive (L, d)
  obtain ⟨hDiv, hWeak⟩ := solve_spec a B E hE hCoercive (L, d)
  have hMem := w.1.property
  change ∃ u : EnergyRep Ω K, strainCoordinates Ω u.gradient = (w.1 : StrainLp Ω) at hMem
  obtain ⟨u, hu⟩ := hMem
  have hw : energyStrain u = w.1 := Subtype.ext hu
  refine ⟨u, w.2, ?_, fun v => ?_⟩
  · change B w.1 = d at hDiv
    rw [← hw, energyDivergence_energyStrain] at hDiv
    exact hDiv
  · have ht := hWeak (energyStrain v)
    change a w.1 (energyStrain v) - ⟪w.2, B (energyStrain v)⟫_ℝ = L (energyStrain v) at ht
    rw [← hw, show B = energyDivergence Ω K from rfl, energyDivergence_energyStrain] at ht
    exact ht

end

end DropFormation.Manuscript.AppC.Lemma03VariationalInverse
