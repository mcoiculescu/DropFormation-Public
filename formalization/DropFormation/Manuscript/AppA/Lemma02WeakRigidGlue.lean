import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Gluing almost-everywhere constants in Lemma A.2

Two constants representing the same function almost everywhere on intersecting
open balls agree. The resulting locally constant function on the domain is
constant by connectedness, and a countable subcover gives the global equality
almost everywhere.
-/

open Filter MeasureTheory Set

namespace DropFormation.Manuscript.AppA.Lemma02WeakRigidGlue

/-- A locally almost-everywhere constant function on a connected domain in
Cartesian space is almost everywhere constant on the entire domain. -/
theorem exists_ae_eq_const_of_locally_ae_eq_const {E : Type*}
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {f : EuclideanSpace ℝ (Fin 3) → E}
    (hΩ : IsConnected Ω)
    (hLocal : ∀ x ∈ Ω, ∃ r : ℝ, 0 < r ∧ Metric.ball x r ⊆ Ω ∧
      ∃ c : E, f =ᵐ[volume.restrict (Metric.ball x r)] fun _ => c) :
    ∃ c : E, f =ᵐ[volume.restrict Ω] fun _ => c := by
  classical
  choose r hr hsub c hc using fun x : Ω => hLocal x x.property
  let B (x : Ω) := Metric.ball (x : EuclideanSpace ℝ (Fin 3)) (r x)
  have hB : ∀ x, IsOpen (B x) := fun _ => Metric.isOpen_ball
  have hcenter (x : Ω) : (x : EuclideanSpace ℝ (Fin 3)) ∈ B x :=
    Metric.mem_ball_self (hr x)
  have hlocal : IsLocallyConstant c := by
    apply (IsLocallyConstant.iff_exists_open c).2
    intro x
    refine ⟨Subtype.val ⁻¹' B x, (hB x).preimage continuous_subtype_val, hcenter x, ?_⟩
    intro y hy
    have hne : (volume : Measure (EuclideanSpace ℝ (Fin 3))) (B x ∩ B y) ≠ 0 :=
      ((hB x).inter (hB y)).measure_ne_zero volume ⟨y, hy, hcenter y⟩
    let : (ae (volume.restrict (B x ∩ B y))).NeBot :=
      ae_neBot.2 (mt Measure.restrict_eq_zero.1 hne)
    have hxAE : ∀ᵐ z ∂volume.restrict (B x ∩ B y), f z = c x :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_left (hc x)
    have hyAE : ∀ᵐ z ∂volume.restrict (B x ∩ B y), f z = c y :=
      ae_restrict_of_ae_restrict_of_subset inter_subset_right (hc y)
    obtain ⟨z, hxz, hyz⟩ := (hxAE.and hyAE).exists
    exact hyz.symm.trans hxz
  let : PreconnectedSpace Ω := Subtype.preconnectedSpace hΩ.isPreconnected
  obtain ⟨x₀, hx₀⟩ := hΩ.nonempty
  let a := c ⟨x₀, hx₀⟩
  have hcover : (⋃ x, B x) = Ω := by
    refine Subset.antisymm (iUnion_subset hsub) ?_
    intro x hx
    exact mem_iUnion.2 ⟨⟨x, hx⟩, hcenter ⟨x, hx⟩⟩
  obtain ⟨T, hT, hcountableCover⟩ := TopologicalSpace.isOpen_iUnion_countable B hB
  refine ⟨a, ?_⟩
  change ∀ᵐ z ∂volume.restrict Ω, f z = a
  rw [← hcover, ← hcountableCover]
  apply (ae_restrict_biUnion_iff B hT (fun z => f z = a)).2
  intro x _
  have hconst : c x = a := hlocal.apply_eq_of_preconnectedSpace x ⟨x₀, hx₀⟩
  rw [← hconst]
  exact hc x

end DropFormation.Manuscript.AppA.Lemma02WeakRigidGlue
