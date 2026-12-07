import DropFormation.Manuscript.S07.Prop01AxialDerivative
import DropFormation.Manuscript.S07.Prop01GraphDerivativeFromEvaluation
import DropFormation.Manuscript.S07.Prop01MovingEvaluation

/-!
# The graph equation for an affine restart

The graph velocity supplier gives the graph trace after axial translation.
The scalar chain rule and the Banach-valued fundamental theorem of calculus
then identify the derivative in the actual little Hölder path class.
-/

namespace DropFormation.Manuscript.S07.Prop01AffineGraphEquation

open Filter Set
open scoped Topology
open Prop01AxialDerivative Prop01GraphDerivativeFromEvaluation Prop01MovingEvaluation

/-- The graph obtained by translating space and changing the speed of time. -/
def affineGraph {L : ℝ} (h : ℝ → AddCircle L → ℝ) (t₀ q b : ℝ) :
    ℝ → AddCircle L → ℝ :=
  fun s z ↦ h (t₀ + q * s) (z + ((b * s : ℝ) : AddCircle L))

theorem liftCircle_affineGraph {L : ℝ} (h : ℝ → AddCircle L → ℝ) (t₀ q b s z : ℝ) :
    liftCircle L (affineGraph h t₀ q b s) z =
      liftCircle L (h (t₀ + q * s)) (z + b * s) := by
  simp only [liftCircle, affineGraph, AddCircle.coe_add]

/-- The restarted graph has the derivative (qG(v)+b\partial_zv) in
(c^{2,α}) whenever the graph-velocity trace agrees after translation.
The continuous candidate path and velocity trace are explicit premises. -/
theorem hasGraphTimeRegularity_affine_of_trace {L α T t₀ q b ℓ : ℝ} [Fact (0 < L)]
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L}
    (hreg : HasGraphTimeRegularity (Ico 0 T) α h) (hkin : KinematicOn (Ico 0 T) h u)
    (ht₀ : 0 ≤ t₀) (hq : 0 < q) (hFit : t₀ + q * ℓ < T)
    (hα : α ∈ Ioo (0 : ℝ) 1)
    {v₃ : ℝ → LittleHolder L 3 α} (hv₃ : ContinuousOn v₃ (Icc 0 ℓ))
    (hvals : ∀ s ∈ Icc 0 ℓ, (fun z ↦ v₃ s z) = affineGraph h t₀ q b s)
    (G : LittleHolder L 3 α → LittleHolder L 2 α)
    (hGc : ContinuousOn (fun s ↦ G (v₃ s)) (Icc 0 ℓ))
    (hG : ∀ s ∈ Ioo 0 ℓ, ∀ z : ℝ,
      liftCircle L (G (v₃ s)) z = kinematicVelocity (h (t₀ + q * s)) (u (t₀ + q * s)) (z + b * s)) :
    HasGraphTimeRegularity (Icc 0 ℓ) α (affineGraph h t₀ q b) ∧
      ∀ s ∈ Icc 0 ℓ, HasDerivWithinAt
        (fun r ↦ lowerAxialOrder (k := 2) (Fact.out : 0 < L) hα.1.le hα.2.le (v₃ r))
        (q • G (v₃ s) + b • axialDerivative (k := 2) (v₃ s)) (Icc 0 ℓ) s := by
  let J : LittleHolder L 3 α →L[ℝ] LittleHolder L 2 α :=
    lowerAxialOrder (k := 2) (Fact.out : 0 < L) hα.1.le hα.2.le
  let D : LittleHolder L 3 α →L[ℝ] LittleHolder L 2 α := axialDerivative (k := 2)
  let v₂ (s : ℝ) := J (v₃ s)
  have hv₂ : ContinuousOn v₂ (Icc 0 ℓ) := J.continuous.comp_continuousOn hv₃
  have hvals₂ (s : ℝ) (hs : s ∈ Icc 0 ℓ) :
      (fun z ↦ v₂ s z) = affineGraph h t₀ q b s := by
    change (fun z ↦ v₃ s z) = affineGraph h t₀ q b s
    exact hvals s hs
  let d (s : ℝ) := q • G (v₃ s) + b • D (v₃ s)
  have hdc : ContinuousOn d (Icc 0 ℓ) :=
    (hGc.const_smul q).add ((D.continuous.comp_continuousOn hv₃).const_smul b)
  have hPoint (z s : ℝ) (hs : s ∈ Ioo 0 ℓ) :
      HasDerivAt (fun r ↦ liftCircle L (v₂ r) z) (liftCircle L (d s) z) s := by
    have ht : t₀ + q * s ∈ Ioo 0 T :=
      ⟨add_pos_of_nonneg_of_pos ht₀ (mul_pos hq hs.1),
        (add_lt_add_of_le_of_lt (le_refl t₀) (mul_lt_mul_of_pos_left hs.2 hq)).trans hFit⟩
    have hDer := hasDerivAt_reparametrized_kinematicVelocity (s := s) (z := z) (b := b) hreg hkin ht
    have hSpace : liftCircle L (v₃ s) = fun x ↦ liftCircle L (h (t₀ + q * s)) (x + b * s) := by
      funext x
      rw [show (v₃ s : AddCircle L → ℝ) = affineGraph h t₀ q b s from
        hvals s (Ioo_subset_Icc_self hs), liftCircle_affineGraph]
    have hRate : liftCircle L (d s) z =
        q * kinematicVelocity (h (t₀ + q * s)) (u (t₀ + q * s)) (z + b * s) +
          b * deriv (liftCircle L (h (t₀ + q * s))) (z + b * s) := by
      change (q • G (v₃ s) + b • D (v₃ s)) (z : AddCircle L) = _
      rw [littleHolder_add_apply, littleHolder_smul_apply, littleHolder_smul_apply]
      change q * liftCircle L (G (v₃ s)) z + b * liftCircle L (D (v₃ s)) z = _
      rw [hG s hs, show liftCircle L (D (v₃ s)) = deriv (liftCircle L (v₃ s)) from
        liftCircle_axialDerivative (k := 2) (v₃ s), hSpace, deriv_comp_add_const]
    rw [hRate]
    refine hDer.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hs] with r hr
    rw [show (v₂ r : AddCircle L → ℝ) = affineGraph h t₀ q b r from
      hvals₂ r (Ioo_subset_Icc_self hr), liftCircle_affineGraph]
  have hDer (s : ℝ) (hs : s ∈ Icc 0 ℓ) : HasDerivWithinAt v₂ (d s) (Icc 0 ℓ) s :=
    hasDerivWithinAt_of_liftCircle_hasDerivAt hv₂ hdc hPoint hs
  exact ⟨⟨v₃, v₂, d, hv₃, hv₂, hdc, fun s hs ↦ ⟨hvals s hs, hvals₂ s hs⟩, hDer⟩, hDer⟩

end DropFormation.Manuscript.S07.Prop01AffineGraphEquation
