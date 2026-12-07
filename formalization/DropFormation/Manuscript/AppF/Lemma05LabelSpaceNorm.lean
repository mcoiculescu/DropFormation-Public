import DropFormation.Manuscript.AppF.Lemma05MixedTime
import DropFormation.Manuscript.AppF.Lemma05TimeNorm

/-!
# Time regularity of the label derivatives in their supremum norms

Joint continuity of each spatial derivative is continuity of its compact
restriction in the supremum norm. The mixed derivative and the uniform
mean value estimate give the time derivative in the same norm.
-/

namespace DropFormation.Manuscript.AppF.Lemma05LabelSpaceNorm

open Set
open DropFormation.Manuscript.AppF.Lemma05MixedTime
open DropFormation.Manuscript.AppF.Lemma05TimeNorm

private noncomputable def restrictJet {T : Type*} [TopologicalSpace T] {n : ℕ} {F : T → ℝ → ℝ}
    (hF : JointSpatialJets n F) (K : Set ℝ) (t : T) : C(K, ℝ) :=
  ⟨fun x => iteratedDeriv n (F t) x,
    (hF.joint n le_rfl).comp (continuous_const.prodMk continuous_subtype_val)⟩

private theorem continuous_restrictJet {T : Type*} [TopologicalSpace T] {n : ℕ} {F : T → ℝ → ℝ}
    (hF : JointSpatialJets n F) (K : Set ℝ) : Continuous (restrictJet hF K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  exact (hF.joint n le_rfl).comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

/-- The order-`n` spatial derivative is continuously differentiable in
the supremum norm on each compact label interval, including at time zero. -/
theorem exists_timeDerivative_restricted_spatialJet {times K : Set ℝ} [CompactSpace K]
    (hS : OrdConnected times) {F G : ℝ → ℝ → ℝ} {n : ℕ}
    (hF : JointSpatialJets n (fun (t : times) => F t))
    (hG : JointSpatialJets n (fun (t : times) => G t))
    (hTime : ∀ t ∈ times, ∀ x, HasDerivWithinAt (fun u => F u x) (G t x) times t) :
    ∃ f g : ℝ → C(K, ℝ), ContinuousOn f times ∧ ContinuousOn g times ∧
      (∀ t ∈ times, ∀ x : K, f t x = iteratedDeriv n (F t) x ∧ g t x = iteratedDeriv n (G t) x) ∧
      ∀ t ∈ times, HasDerivWithinAt f (g t) times t := by
  classical
  let f (t : ℝ) := if ht : t ∈ times then restrictJet hF K ⟨t, ht⟩ else 0
  let g (t : ℝ) := if ht : t ∈ times then restrictJet hG K ⟨t, ht⟩ else 0
  have hContF : ContinuousOn f times := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : times.domRestrict f = restrictJet hF K :=
      funext fun t => by simp only [Set.domRestrict, f, dite_eq_left t.2]
    rw [he]
    exact continuous_restrictJet hF K
  have hContG : ContinuousOn g times := by
    rw [continuousOn_iff_continuous_domRestrict]
    have he : times.domRestrict g = restrictJet hG K :=
      funext fun t => by simp only [Set.domRestrict, g, dite_eq_left t.2]
    rw [he]
    exact continuous_restrictJet hG K
  have hValues (t : ℝ) (ht : t ∈ times) (x : K) :
      f t x = iteratedDeriv n (F t) x ∧ g t x = iteratedDeriv n (G t) x := by
    constructor
    · simp only [f, dite_eq_left ht, restrictJet, ContinuousMap.coe_mk]
    · simp only [g, dite_eq_left ht, restrictJet, ContinuousMap.coe_mk]
  refine ⟨f, g, hContF, hContG, hValues, fun t ht => ?_⟩
  apply hasDerivWithinAt_continuousMap (convex_iff_ordConnected.mpr hS) hContG ht
  intro u hu x
  rw [(hValues u hu x).2]
  exact (hasDerivWithinAt_iteratedDeriv_of_timeDerivative hS hF hG hTime ⟨u, hu⟩ x).congr_of_mem
    (fun v hv => (hValues v hv x).1) hu

end DropFormation.Manuscript.AppF.Lemma05LabelSpaceNorm
