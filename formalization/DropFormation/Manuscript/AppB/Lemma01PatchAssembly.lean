import DropFormation.Definitions.ClosedPatchHolder
import DropFormation.Manuscript.AppB.Lemma01SideChart

/-!
# Assembling the local estimates on the half-slab

Local jets of the same field agree on the interior of an overlap. Their
continuous extensions then agree on its closure. Taking the local jet at
each point's own centre gives global closed-patch jets and a uniform
Hölder estimate.
-/

namespace DropFormation.Manuscript.AppB.Lemma01PatchAssembly

open Set
open scoped Topology

section Jets

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The closed extensions agree on the closure of the common open patch. -/
theorem jet_eq_on_closure_inter {V W : Set E} {f : E → F} {k j : ℕ}
    (J : ClosedPatchJets V f k) (K : ClosedPatchJets W f k) (hj : j ≤ k) :
    EqOn (J.jet j) (K.jet j) (closure (V ∩ W)) := by
  have hInterior : EqOn (J.jet j) (K.jet j) (V ∩ W) := by
    intro x hx
    calc
      J.jet j x = iteratedFDerivWithin ℝ j f V x := J.agree j hj hx.1
      _ = iteratedFDerivWithin ℝ j f (V ∩ W) x :=
        (iteratedFDerivWithin_inter_open K.isOpen hx.2).symm
      _ = iteratedFDerivWithin ℝ j f W x := by
        rw [inter_comm V W, iteratedFDerivWithin_inter_open J.isOpen hx.1]
      _ = K.jet j x := (K.agree j hj hx.2).symm
  exact hInterior.of_subset_closure
    ((J.continuous j hj).mono (closure_mono inter_subset_left))
    ((K.continuous j hj).mono (closure_mono inter_subset_right)) subset_closure (Subset.rfl)

omit [NormedSpace ℝ E] in
private theorem mem_closure_patch {U : Set E} {x y : E} {R : ℝ}
    (hy : y ∈ closure U) (hBall : y ∈ Metric.ball x R) : y ∈ closure (U ∩ Metric.ball x R) :=
  Metric.isOpen_ball.closure_inter ⟨hy, hBall⟩

private noncomputable def gluedJet {U : Set E} {f : E → F} {k : ℕ} {R : ℝ}
    (J : ∀ c : closure U, ClosedPatchJets (U ∩ Metric.ball (c : E) R) f k) (j : ℕ) (x : E) :
    SpatialJet E F j := by
  classical
  exact if hx : x ∈ closure U then (J ⟨x, hx⟩).jet j x else 0

private theorem gluedJet_eq_local {U : Set E} {f : E → F} {k j : ℕ} {R : ℝ}
    (hR : 0 < R) (J : ∀ c : closure U, ClosedPatchJets (U ∩ Metric.ball (c : E) R) f k)
    (c : closure U) (hj : j ≤ k) {x : E} (hx : x ∈ closure (U ∩ Metric.ball (c : E) R)) :
    gluedJet J j x = (J c).jet j x := by
  have hxU : x ∈ closure U := closure_mono inter_subset_left hx
  have hNear : x ∈ closure ((U ∩ Metric.ball (c : E) R) ∩ Metric.ball x R) :=
    mem_closure_patch hx (Metric.mem_ball_self hR)
  have hSubset : (U ∩ Metric.ball (c : E) R) ∩ Metric.ball x R ⊆
      (U ∩ Metric.ball x R) ∩ (U ∩ Metric.ball (c : E) R) :=
    fun _ hy => ⟨⟨hy.1.1, hy.2⟩, hy.1⟩
  classical
  rw [gluedJet, dite_eq_left hxU]
  exact jet_eq_on_closure_inter (J ⟨x, hxU⟩) (J c) hj (closure_mono hSubset hNear)

/-- A common field with local closed jets at every centre has closed jets on the whole patch. -/
noncomputable def glueClosedPatchJets {U : Set E} {f : E → F} {k : ℕ} {R : ℝ}
    (hU : IsOpen U) (hR : 0 < R)
    (J : ∀ c : closure U, ClosedPatchJets (U ∩ Metric.ball (c : E) R) f k) :
    ClosedPatchJets U f k where
  isOpen := hU
  contDiffOn := by
    apply contDiffOn_of_locally_contDiffOn
    intro x hx
    exact ⟨Metric.ball x R, Metric.isOpen_ball, Metric.mem_ball_self hR,
      (J ⟨x, subset_closure hx⟩).contDiffOn⟩
  jet := gluedJet J
  agree := by
    intro j hj x hx
    let c : closure U := ⟨x, subset_closure hx⟩
    have hBall : x ∈ Metric.ball (c : E) R := Metric.mem_ball_self hR
    have hxPatch : x ∈ U ∩ Metric.ball (c : E) R := ⟨hx, hBall⟩
    exact (gluedJet_eq_local hR J c hj (subset_closure hxPatch)).trans
      (((J c).agree j hj hxPatch).trans (iteratedFDerivWithin_inter_open Metric.isOpen_ball hBall))
  continuous := by
    intro j hj x hx
    let c : closure U := ⟨x, hx⟩
    have hBall : x ∈ Metric.ball (c : E) R := Metric.mem_ball_self hR
    have hSubset : closure U ∩ Metric.ball (c : E) R ⊆ closure (U ∩ Metric.ball (c : E) R) :=
      Metric.isOpen_ball.closure_inter
    have hEq : EqOn (gluedJet J j) ((J c).jet j) (closure U ∩ Metric.ball (c : E) R) :=
      fun _ hy => gluedJet_eq_local hR J c hj (hSubset hy)
    have hLocal := ((J c).continuous j hj).mono hSubset |>.congr hEq
    exact (continuousWithinAt_inter (Metric.isOpen_ball.mem_nhds hBall)).mp
      (hLocal x ⟨hx, hBall⟩)

/-- The glued jets agree with each input through the entire closure of its patch. -/
theorem glueClosedPatchJets_jet_eq {U : Set E} {f : E → F} {k j : ℕ} {R : ℝ}
    (hU : IsOpen U) (hR : 0 < R)
    (J : ∀ c : closure U, ClosedPatchJets (U ∩ Metric.ball (c : E) R) f k)
    (c : closure U) (hj : j ≤ k) {x : E} (hx : x ∈ closure (U ∩ Metric.ball (c : E) R)) :
    (glueClosedPatchJets hU hR J).jet j x = (J c).jet j x :=
  gluedJet_eq_local hR J c hj hx

/-- The local jet budgets give global closed Hölder jets with the same suprema. -/
theorem glueClosedPatchJets_holderBound {U : Set E} {f : E → F} {k : ℕ} {R β H : ℝ} {M : ℕ → ℝ}
    (hU : IsOpen U) (hR : 0 < R) (hβ : 0 ≤ β)
    (J : ∀ c : closure U, ClosedPatchJets (U ∩ Metric.ball (c : E) R) f k)
    (hM : ∀ j ≤ k, 0 ≤ M j) (hH : 0 ≤ H) (hBound : ∀ c, (J c).HolderBound β M H) :
    (glueClosedPatchJets hU hR J).HolderBound β M (max H (2 * M k / R ^ β)) := by
  let G := glueClosedPatchJets hU hR J
  have hSup : ∀ j ≤ k, ∀ x ∈ closure U, ‖G.jet j x‖ ≤ M j := by
    intro j hj x hx
    let c : closure U := ⟨x, hx⟩
    have hxPatch : x ∈ closure (U ∩ Metric.ball (c : E) R) :=
      mem_closure_patch hx (Metric.mem_ball_self hR)
    change ‖(glueClosedPatchJets hU hR J).jet j x‖ ≤ M j
    rw [glueClosedPatchJets_jet_eq hU hR J c hj hxPatch]
    exact (hBound c).jet_le j hj x hxPatch
  have hNear : ∀ x ∈ closure U, ∀ y ∈ closure U, dist x y < R →
      ‖G.jet k x - G.jet k y‖ ≤ H * dist x y ^ β := by
    intro x hx y hy hxy
    by_cases heq : x = y
    · subst y
      rw [sub_self, norm_zero]
      exact mul_nonneg hH (Real.rpow_nonneg dist_nonneg _)
    · let c : closure U := ⟨x, hx⟩
      have hxPatch : x ∈ closure (U ∩ Metric.ball (c : E) R) :=
        mem_closure_patch hx (Metric.mem_ball_self hR)
      have hyPatch : y ∈ closure (U ∩ Metric.ball (c : E) R) :=
        mem_closure_patch hy (Metric.mem_ball.mpr ((dist_comm y x).trans_lt hxy))
      change ‖(glueClosedPatchJets hU hR J).jet k x - (glueClosedPatchJets hU hR J).jet k y‖ ≤ _
      rw [glueClosedPatchJets_jet_eq hU hR J c le_rfl hxPatch,
        glueClosedPatchJets_jet_eq hU hR J c le_rfl hyPatch]
      exact (hBound c).increment_le x hxPatch y hyPatch heq
  refine ⟨hM, hH.trans (le_max_left _ _), hSup, fun x hx y hy _ => ?_⟩
  exact Lemma01SideChart.holder_bound_of_near_pairs hR hβ (hM k le_rfl) (hSup k le_rfl) hNear hx hy

end Jets

private theorem halfBall_subset_ball {X : Type*} [PseudoMetricSpace X] {x y : X} {ρ : ℝ}
    (hxy : dist x y < ρ / 2) : Metric.ball x (ρ / 2) ⊆ Metric.ball y ρ := by
  intro z hz
  have hzx : dist z x < ρ / 2 := Metric.mem_ball.mp hz
  exact Metric.mem_ball.mpr ((dist_triangle z x y).trans_lt (by linarith only [hzx, hxy]))

open Lemma01OrthogonalAction ScreenedPressureSlab Lemma01SideChart in
/-- Half-sized patches cover the closed half-slab, including its artificial axial edges. -/
theorem closedHalfSlab_local_cover {h : ℝ → ℝ} {K R : ℝ} (hK : 0 ≤ K) (hR₀ : 0 < R) (hR₁ : R ≤ 1 / 8)
    (hLower : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z)
    (hLip : ∀ z ∈ Ioo (-1 : ℝ) 1, ∀ t ∈ Ioo (-1 : ℝ) 1, |h z - h t| ≤ K * |z - t|)
    {x : Cartesian} (hx : x ∈ closure (unitSlab h (1 / 2))) :
    let ρ := R / (4 * (1 + K))
    Metric.ball x (ρ / 2) ⊆ unitSlab h 1 ∨ ∃ y ∈ unitSlab h (1 / 2), ∃ θ : Real.Angle,
      rotation θ x ∈ closure (unitSlab h (1 / 2)) ∧
      Metric.ball (rotation θ x) (ρ / 2) ⊆ Metric.ball (meridianPoint (h (y 2)) (y 2)) R ∧
      Metric.ball (meridianPoint (h (y 2)) (y 2)) R ⊆ positiveSidePatch := by
  dsimp only
  let ρ := R / (4 * (1 + K))
  have hρ : 0 < ρ := div_pos hR₀ (mul_pos (by norm_num) (by linarith only [hK]))
  obtain ⟨y, hy, hxy⟩ := Metric.mem_closure_iff.mp hx (ρ / 2) (half_pos hρ)
  rcases halfSlab_local_cover hK hR₀ hR₁ hLower hLip hy with hInterior | ⟨θ, _, hSide, hPatch⟩
  · exact Or.inl ((halfBall_subset_ball hxy).trans hInterior)
  · have hRotDist : dist (rotation θ x) (rotation θ y) < ρ / 2 := by
      rw [(rotation θ).isometry.dist_eq]
      exact hxy
    have hRotMaps : MapsTo (rotation θ) (unitSlab h (1 / 2)) (unitSlab h (1 / 2)) :=
      fun w hw => (rotation_mem_unitSlab θ h (1 / 2) w).mpr hw
    exact Or.inr ⟨y, hy, θ, (hRotMaps.closure (rotation θ).continuous) hx,
      (halfBall_subset_ball hRotDist).trans hSide, hPatch⟩

end DropFormation.Manuscript.AppB.Lemma01PatchAssembly
