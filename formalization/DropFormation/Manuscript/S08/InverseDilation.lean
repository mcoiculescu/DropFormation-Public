import DropFormation.Manuscript.S08.AsymptoticDilation

/-!
# Inverse radius and time dilations

Applying the reciprocal length and velocity factors recovers the original
periodic graph. The equality of the lengths identifies the additive circles.
-/

namespace DropFormation.Manuscript.S08.InverseDilation

open Filter Set
open scoped Topology
open ParameterDilation AsymptoticDilation

noncomputable section

theorem inverse_period {a : ℝ} (ha : 0 < a) (L : ℝ) : a⁻¹ * (a * L) = L := by
  rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]

theorem contractCircle_symm_coe {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (x : ℝ) :
    (contractCircle ha hL).symm (x : AddCircle L) = ((a * x : ℝ) : AddCircle (a * L)) := by
  apply (contractCircle ha hL).injective
  rw [Homeomorph.apply_symm_apply, contractCircle_coe, ← mul_assoc,
    inv_mul_cancel₀ ha.ne', one_mul]

def reindexRadius {L M : ℝ} (e : M = L) (h : AddCircle M → ℝ) : AddCircle L → ℝ :=
  cast (congrArg (fun k : ℝ ↦ AddCircle k → ℝ) e) h

theorem liftCircle_reindexRadius {L M : ℝ} (e : M = L) (h : AddCircle M → ℝ) :
    liftCircle L (reindexRadius e h) = liftCircle M h := by
  cases e
  rfl

def unscaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (h : AddCircle (a * L) → ℝ) :
    AddCircle L → ℝ :=
  reindexRadius (inverse_period ha L) (scaledRadius (inv_pos.mpr ha) (mul_pos ha hL) h)

theorem liftCircle_unscaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle (a * L) → ℝ) (x : ℝ) :
    liftCircle L (unscaledRadius ha hL h) x = a⁻¹ * liftCircle (a * L) h (a * x) := by
  simp only [unscaledRadius, liftCircle_reindexRadius, liftCircle_scaledRadius, inv_inv]

theorem unscaledRadius_scaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle L → ℝ) : unscaledRadius ha hL (scaledRadius ha hL h) = h := by
  funext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  change liftCircle L (unscaledRadius ha hL (scaledRadius ha hL h)) x = liftCircle L h x
  simp only [liftCircle_unscaledRadius, liftCircle_scaledRadius, ← mul_assoc,
    inv_mul_cancel₀ ha.ne', one_mul]

theorem scaledRadius_unscaledRadius {a L : ℝ} (ha : 0 < a) (hL : 0 < L)
    (h : AddCircle (a * L) → ℝ) : scaledRadius ha hL (unscaledRadius ha hL h) = h := by
  funext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  change liftCircle (a * L) (scaledRadius ha hL (unscaledRadius ha hL h)) x = liftCircle (a * L) h x
  simp only [liftCircle_scaledRadius, liftCircle_unscaledRadius, ← mul_assoc,
    mul_inv_cancel₀ ha.ne', one_mul]

theorem physicalPinchTime_normalizedTime {a ν : ℝ} (ha : 0 < a) (hν : 0 < ν)
    (t : ℝ) : physicalPinchTime a ν (normalizedTime a ν t) = t := by
  unfold normalizedTime physicalPinchTime
  field_simp [ha.ne', hν.ne']

def unscaledEvolution {a L : ℝ} (ha : 0 < a) (hL : 0 < L) (ν : ℝ)
    (h : ℝ → AddCircle (a * L) → ℝ) : ℝ → AddCircle L → ℝ :=
  fun t ↦ unscaledRadius ha hL (h (physicalPinchTime a ν t))

theorem unscaledEvolution_scaledEvolution {a L ν : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hν : 0 < ν) (h : ℝ → AddCircle L → ℝ) :
    unscaledEvolution ha hL ν (scaledEvolution ha hL ν h) = h := by
  funext t
  simp only [unscaledEvolution, scaledEvolution, normalizedTime_physicalPinchTime ha hν,
    unscaledRadius_scaledRadius]

theorem scaledEvolution_unscaledEvolution {a L ν : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hν : 0 < ν) (h : ℝ → AddCircle (a * L) → ℝ) :
    scaledEvolution ha hL ν (unscaledEvolution ha hL ν h) = h := by
  funext t
  simp only [scaledEvolution, unscaledEvolution, physicalPinchTime_normalizedTime ha hν,
    scaledRadius_unscaledRadius]

end

end DropFormation.Manuscript.S08.InverseDilation
