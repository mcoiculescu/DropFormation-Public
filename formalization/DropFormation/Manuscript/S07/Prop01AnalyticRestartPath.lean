import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Manuscript.S07.Prop01AnalyticFixedPoint
import DropFormation.Manuscript.S07.Prop01AnalyticSmoothing

/-!
# Identification with the analytic fixed-point family

An affine reparametrization of the given graph that is continuous in the
path norm and satisfies the restarted fixed-point equation belongs to the
implicit analytic family by local uniqueness.
-/

namespace DropFormation.Manuscript.S07.Prop01AnalyticRestartPath

open Filter Set
open scoped Topology
open Prop01AnalyticFixedPoint Prop01AnalyticSmoothing

/-- The fixed-point equation and the affine reparametrization identify the
analytic restarted family from the local analytic inverse theorem. -/
theorem hasAnalyticRestartPath_of_fixedPoint_graph {L α T t₀ ℓ : ℝ}
    {h : ℝ → AddCircle L → ℝ}
    {W : ℝ × ℝ → C(Icc (0 : ℝ) ℓ, LittleHolder L 3 α)}
    {Φ : (ℝ × ℝ) × C(Icc (0 : ℝ) ℓ, LittleHolder L 3 α) →
      C(Icc (0 : ℝ) ℓ, LittleHolder L 3 α)}
    (hΦ : AnalyticAt ℝ Φ ((1, 0), W (1, 0)))
    (hBound : ‖(fderiv ℝ Φ ((1, 0), W (1, 0))).comp
      (ContinuousLinearMap.inr ℝ (ℝ × ℝ) C(Icc (0 : ℝ) ℓ, LittleHolder L 3 α))‖ < 1)
    (hW : ContinuousAt W (1, 0))
    (hFixed : ∀ᶠ qb in 𝓝 ((1 : ℝ), (0 : ℝ)), Φ (qb, W qb) = W qb)
    (hAffine : ∀ᶠ qb in 𝓝 ((1 : ℝ), (0 : ℝ)), ∀ τ : Icc (0 : ℝ) ℓ,
      t₀ + qb.1 * (τ : ℝ) ∈ Ico 0 T → ∀ z : ℝ,
        liftCircle L (W qb τ) z =
          liftCircle L (h (t₀ + qb.1 * (τ : ℝ))) (z + qb.2 * (τ : ℝ))) :
    HasAnalyticRestartPath (α := α) h T t₀ ℓ := by
  obtain ⟨V, _, hV, _, hUnique⟩ :=
    exists_analytic_fixedPoint_near hΦ hFixed.self_of_nhds hBound
  have hTendsto : Tendsto (fun qb : ℝ × ℝ ↦ (qb, W qb))
      (𝓝 ((1 : ℝ), (0 : ℝ))) (𝓝 (((1 : ℝ), (0 : ℝ)), W (1, 0))) :=
    (continuousAt_id.prodMk hW).tendsto
  refine ⟨V, hV, ?_⟩
  filter_upwards [hTendsto.eventually hUnique, hFixed, hAffine] with qb hqbU hqbF hqbA
  intro τ hτ z
  have hEq : W qb = V qb := hqbU hqbF
  rw [← hEq]
  exact hqbA τ hτ z

end DropFormation.Manuscript.S07.Prop01AnalyticRestartPath
