import DropFormation.Manuscript.S08.CoefficientDilation
import DropFormation.Manuscript.S08.InverseDilation
import DropFormation.Manuscript.S08.LittleHolderDilation

/-!
# Inverse transport of the positive Stokes evolution

Normalizing a physical evolution by the reciprocal factors preserves the
initial profile and the common time interval after reindexing the period.
This transports both uniqueness and absence of a positive extension.
-/

namespace DropFormation.Manuscript.S08.PhysicalEvolutionDilation

open Filter Set
open scoped Topology
open ParameterDilation AsymptoticDilation InverseDilation

noncomputable section

open LittleHolderDilation CoefficientDilation

private theorem reindex_positiveEvolution {P Q : ℝ} [Fact (0 < P)] [Fact (0 < Q)]
    (e : P = Q) {η γ α T : ℝ} {h₀ : AddCircle P → ℝ} {h : ℝ → AddCircle P → ℝ}
    (hs : IsPositiveStokesEvolution η γ α T h₀ h) :
    IsPositiveStokesEvolution η γ α T (reindexRadius e h₀) (fun t ↦ reindexRadius e (h t)) := by
  cases e
  exact hs

/-- Normalize a physical Stokes evolution by reciprocal length and speed. -/
theorem isPositiveStokesEvolution_unscaled {a L η γ α T : ℝ} (ha : 0 < a) (hL : 0 < L)
    [Fact (0 < L)] [Fact (0 < a * L)] (hη : 0 < η) (hγ : 0 < γ)
    {h₀ : AddCircle (a * L) → ℝ} {h : ℝ → AddCircle (a * L) → ℝ}
    (hs : IsPositiveStokesEvolution η γ α T h₀ h) :
    IsPositiveStokesEvolution 1 1 α (normalizedTime a (γ / η) T)
      (unscaledRadius ha hL h₀) (unscaledEvolution ha hL (γ / η) h) := by
  let ν := γ / η
  have hν : 0 < ν := div_pos hγ hη
  have haInv := inv_pos.mpr ha
  have hLa := mul_pos ha hL
  let : Fact (0 < a⁻¹ * (a * L)) := ⟨mul_pos haInv hLa⟩
  have hslope : γ⁻¹ * (η / 1) = ν⁻¹ := by
    rw [div_one, show ν = γ / η from rfl, inv_div, div_eq_mul_inv, mul_comm]
  have hout := isPositiveStokesEvolution_scaled_of_transport haInv hLa
    (η := 1) (γ := 1) (q := γ⁻¹) (inv_pos.mpr hν) hs (fun hc hp hd hf ↦ by
      simpa only [inv_mul_cancel₀ hγ.ne', hslope] using
        classicalStokes_scaled_between haInv hLa (η := 1) one_ne_zero hγ.ne' γ⁻¹ hc hp hd hf)
  have hcast := reindex_positiveEvolution (inverse_period ha L) hout
  have htime (t : ℝ) : (ν⁻¹ * (a⁻¹)⁻¹) * t = physicalPinchTime a ν t := by
    rw [physicalPinchTime, inv_inv, div_eq_mul_inv, mul_comm ν⁻¹ a]
  have hT : (a⁻¹ / ν⁻¹) * T = normalizedTime a ν T := by
    rw [normalizedTime, div_eq_mul_inv, inv_inv, mul_comm a⁻¹ ν]
  change IsPositiveStokesEvolution 1 1 α (normalizedTime a ν T)
    (unscaledRadius ha hL h₀) (unscaledEvolution ha hL ν h)
  unfold unscaledEvolution unscaledRadius
  simp only [hT, htime] at hcast
  exact hcast

/-- Uniqueness on each common positive interval and maximality are invariant
under the dilation of length and velocity. -/
theorem isUniqueMaximalStokesEvolution_scaled {a L η γ α T : ℝ} (ha : 0 < a) (hL : 0 < L)
    [Fact (0 < L)] [Fact (0 < a * L)] (hη : 0 < η) (hγ : 0 < γ)
    {h₀ : AddCircle L → ℝ} {h : ℝ → AddCircle L → ℝ}
    (hs : IsUniqueMaximalStokesEvolution 1 1 α T h₀ h) :
    IsUniqueMaximalStokesEvolution η γ α (physicalPinchTime a (γ / η) T)
      (scaledRadius ha hL h₀) (scaledEvolution ha hL (γ / η) h) := by
  let ν := γ / η
  have hν : 0 < ν := div_pos hγ hη
  have hclock : 0 < ν * a⁻¹ := mul_pos hν (inv_pos.mpr ha)
  have hclockPos (R : ℝ) (hR : 0 < R) : 0 < normalizedTime a ν R := mul_pos hclock hR
  have hclockLt {t r : ℝ} (htr : t < r) : normalizedTime a ν t < normalizedTime a ν r :=
    mul_lt_mul_of_pos_left htr hclock
  have hclockZero {t : ℝ} (ht : 0 ≤ t) : 0 ≤ normalizedTime a ν t := mul_nonneg hclock.le ht
  have hphys := normalizedTime_physicalPinchTime ha hν T
  constructor
  · intro R hR g hg t ht
    have hg' := isPositiveStokesEvolution_unscaled ha hL hη hγ hg
    rw [unscaledRadius_scaledRadius] at hg'
    have htT := (hclockLt (ht.2.trans_le (min_le_left _ _))).trans_eq hphys
    have htR := hclockLt (ht.2.trans_le (min_le_right _ _))
    have hEq := hs.1 (normalizedTime a ν R) (hclockPos R hR) _ hg'
      ⟨hclockZero ht.1, lt_min htT htR⟩
    have hScaled := congrArg (scaledRadius ha hL) hEq
    change scaledRadius ha hL (unscaledEvolution ha hL ν g (normalizedTime a ν t)) =
      scaledRadius ha hL (h (normalizedTime a ν t)) at hScaled
    change g t = scaledRadius ha hL (h (normalizedTime a ν t))
    simpa only [unscaledEvolution, physicalPinchTime_normalizedTime ha hν,
      scaledRadius_unscaledRadius] using hScaled
  · rintro ⟨R, hR, g, hg, heq⟩
    have hg' := isPositiveStokesEvolution_unscaled ha hL hη hγ hg
    rw [unscaledRadius_scaledRadius] at hg'
    have hR' : T < normalizedTime a ν R := hphys.symm.trans_lt (hclockLt hR)
    apply hs.2
    refine ⟨_, hR', _, hg', ?_⟩
    intro t ht
    have hbefore : physicalPinchTime a ν t < physicalPinchTime a ν T :=
      mul_lt_mul_of_pos_left ht.2 (div_pos ha hν)
    have hpos : 0 ≤ physicalPinchTime a ν t := mul_nonneg (div_pos ha hν).le ht.1
    have hEq := congrArg (unscaledRadius ha hL) (heq ⟨hpos, hbefore⟩)
    change unscaledRadius ha hL (g (physicalPinchTime a ν t)) =
      unscaledRadius ha hL (scaledEvolution ha hL ν h (physicalPinchTime a ν t)) at hEq
    change unscaledRadius ha hL (g (physicalPinchTime a ν t)) = h t
    simpa only [scaledEvolution, normalizedTime_physicalPinchTime ha hν,
      unscaledRadius_scaledRadius] using hEq

end

end DropFormation.Manuscript.S08.PhysicalEvolutionDilation
