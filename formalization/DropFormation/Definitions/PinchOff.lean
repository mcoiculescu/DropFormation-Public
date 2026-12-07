import DropFormation.Definitions.Geometry
import DropFormation.Definitions.SimilarityProfile
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Topology.UniformSpace.UniformConvergence

/-!
# The profile and limit conditions of Theorem 1.1

The selection equation and the Eulerian coordinate use Lebesgue measure
on the signed volume coordinate. The exterior conditions use the real
periodic lift, with axial derivatives on compact sets that avoid every
lift of the pinch point.
-/

namespace DropFormation

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace Similarity

/-- The minimum radius of the Eulerian similarity profile. -/
def chiMin (δ : ℝ) : ℝ := 1 / (12 * (δ - 1))

/-- The Eulerian axial scaling exponent. -/
def beta (δ : ℝ) : ℝ := δ - 2

/-- The integrable height moment of order \(k\) in the selection equation. -/
def momentIntegrand (δ : ℝ) (hδ : 2 < δ) (k : ℕ) (y : ℝ) : ℝ :=
  (profile δ hδ y ^ k)⁻¹

theorem momentIntegrand_pos (δ : ℝ) (hδ : 2 < δ) (k : ℕ) (y : ℝ) :
    0 < momentIntegrand δ hδ k y :=
  inv_pos.mpr (pow_pos (zero_lt_one.trans_le (one_le_profile δ hδ y)) k)

theorem continuous_momentIntegrand (δ : ℝ) (hδ : 2 < δ) (k : ℕ) :
    Continuous (momentIntegrand δ hδ k) := by
  apply ((continuous_profile δ hδ).pow k).inv₀
  intro y
  exact (pow_pos (zero_lt_one.trans_le (one_le_profile δ hδ y)) k).ne'

/-- The consistency equation in the introduction, with its moment domain. -/
def IsSelectedExponent (δ : ℝ) (hδ : 2 < δ) : Prop :=
  δ < 3 ∧ Integrable (momentIntegrand δ hδ 3) ∧ Integrable (momentIntegrand δ hδ 4) ∧
    (∫ y : ℝ, momentIntegrand δ hδ 3 y) / (∫ y : ℝ, momentIntegrand δ hδ 4 y) =
      (2 * δ - 1) / (2 * (δ - 1))

/-- The signed Eulerian coordinate \(\xi(y)\) in the introduction. -/
def eulerianCoordinate (δ : ℝ) (hδ : 2 < δ) (y : ℝ) : ℝ :=
  ((chiMin δ) ^ 2)⁻¹ * ∫ v in (0 : ℝ)..y, momentIntegrand δ hδ 2 v

theorem strictMono_eulerianCoordinate (δ : ℝ) (hδ : 2 < δ) :
    StrictMono (eulerianCoordinate δ hδ) := by
  let f := momentIntegrand δ hδ 2
  have hcont : Continuous f := continuous_momentIntegrand δ hδ 2
  have hχ : 0 < chiMin δ := by
    exact div_pos one_pos (mul_pos (by norm_num : (0 : ℝ) < 12)
      (sub_pos.mpr ((by norm_num : (1 : ℝ) < 2).trans hδ)))
  intro a b hab
  have hpos : 0 < ∫ x in a..b, f x :=
    intervalIntegral.integral_pos hab hcont.continuousOn
      (fun x _ ↦ (momentIntegrand_pos δ hδ 2 x).le)
      ⟨a, ⟨le_rfl, hab.le⟩, momentIntegrand_pos δ hδ 2 a⟩
  have hadd : (∫ x in (0 : ℝ)..a, f x) + (∫ x in a..b, f x) = ∫ x in (0 : ℝ)..b, f x :=
    intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable 0 a)
      (hcont.intervalIntegrable a b)
  unfold eulerianCoordinate
  apply mul_lt_mul_of_pos_left _ (inv_pos.mpr (sq_pos_of_pos hχ))
  rw [← hadd]
  exact lt_add_of_pos_right _ hpos

/-- The parametric equation for \(\Phi\). -/
def IsEulerianProfile (δ : ℝ) (hδ : 2 < δ) (Φ : ℝ → ℝ) : Prop :=
  ∀ y, Φ (eulerianCoordinate δ hδ y) = chiMin δ * profile δ hδ y

end Similarity

/-- The infimum over one period. For a continuous radius this is attained. -/
def minimumRadius {L : ℝ} (h : AddCircle L → ℝ) : ℝ := sInf (range h)

theorem isLeast_minimumRadius {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : Continuous h) : IsLeast (range h) (minimumRadius h) :=
  (isCompact_range hh).isLeast_sInf (range_nonempty h)

/-- The theorem's minimum-radius asymptotic as time tends to \(T\) from below. -/
def HasPinchRate {L : ℝ} (h : ℝ → AddCircle L → ℝ) (δ γ η T : ℝ) : Prop :=
  Tendsto (fun t ↦ minimumRadius (h t) / (Similarity.chiMin δ * (γ / η) * (T - t)))
    (𝓝[<] T) (𝓝 1)

/-- The similarity limit uniformly on each of the intervals \([-K,K]\). -/
def HasSimilarityLimit {L : ℝ} (h : ℝ → AddCircle L → ℝ) (Φ : ℝ → ℝ)
    (δ γ η T : ℝ) (zStar : AddCircle L) (scale : ℝ) : Prop :=
  ∀ K : ℝ, 0 < K →
    TendstoUniformlyOn
      (fun t ξ ↦
        h t (zStar + ((scale * Real.rpow (T - t) (Similarity.beta δ) * ξ : ℝ) :
          AddCircle L)) / ((γ / η) * (T - t)))
      Φ (𝓝[<] T) (Icc (-K) K)

/-- The part of the real axial lift away from the copies of \(z_*\). -/
def exteriorLift {L : ℝ} (zStar : AddCircle L) : Set ℝ :=
  {z | (z : AddCircle L) ≠ zStar}

/-- Positive smooth exterior convergence, expressed in the axial lift. -/
def HasSmoothExteriorLimit {L : ℝ} (h : ℝ → AddCircle L → ℝ)
    (T : ℝ) (zStar : AddCircle L) : Prop :=
  ∃ limit : AddCircle L → ℝ,
    (∀ z, z ≠ zStar → 0 < limit z) ∧
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (liftCircle L limit) (exteriorLift zStar) ∧
    ∀ (j : ℕ) (K : Set ℝ), IsCompact K → K ⊆ exteriorLift zStar →
      TendstoUniformlyOn
        (fun t ↦ iteratedDeriv j (liftCircle L (h t)))
        (iteratedDeriv j (liftCircle L limit)) (𝓝[<] T) K

end

end DropFormation
