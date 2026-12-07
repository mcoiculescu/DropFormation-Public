import DropFormation.Manuscript.S08.BootstrapContinuation
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Separation.Hausdorff

/-!
# Continuity of the signed inverse on a moving chart

The map that keeps time fixed and changes the neck label to its signed
coordinate is a continuous injection from a compact space into a Hausdorff
space. Its inverse is therefore jointly continuous on the actual moving image.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.S08.BootstrapContinuationInverse

/-- The time-coordinate pairs in the moving image of the fixed neck. -/
def signedChartImage {T X : Type*} (D : Set T) (K : Set X) (Λ : T → X → ℝ) :
    Set (T × ℝ) :=
  {z | z.1 ∈ D ∧ z.2 ∈ Λ z.1 '' K}

theorem image_signedChart_eq {T X : Type*} (D : Set T) (K : Set X) (Λ : T → X → ℝ) :
    (fun z : T × X => (z.1, Λ z.1 z.2)) '' (D ×ˢ K) = signedChartImage D K Λ := by
  ext z
  constructor
  · rintro ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩
    exact ⟨ht, ⟨s, hs, rfl⟩⟩
  · intro hz
    obtain ⟨s, hs, hΛ⟩ := hz.2
    exact ⟨(z.1, s), ⟨hz.1, hs⟩, Prod.ext rfl hΛ⟩

/-- A slice inverse into the fixed neck is jointly continuous, with its time
coordinate retained, on the moving signed chart. -/
theorem continuousOn_signedInverseMap {T X : Type*} [TopologicalSpace T] [T2Space T] [TopologicalSpace X]
    {D : Set T} {K : Set X} {Λ : T → X → ℝ} {S : T → ℝ → X}
    (hD : IsCompact D) (hK : IsCompact K)
    (hΛ : ContinuousOn (fun z : T × X => Λ z.1 z.2) (D ×ˢ K))
    (hInject : ∀ t ∈ D, InjOn (Λ t) K)
    (hInv : ∀ t ∈ D, ∀ y ∈ Λ t '' K, S t y ∈ K ∧ Λ t (S t y) = y) :
    ContinuousOn (fun z : T × ℝ => (z.1, S z.1 z.2)) (signedChartImage D K Λ) := by
  let f : (D ×ˢ K) → T × ℝ := fun z => (z.1.1, Λ z.1.1 z.1.2)
  have hf : Continuous f :=
    (continuous_fst.comp continuous_subtype_val).prodMk hΛ.domRestrict
  have hfInject : Function.Injective f := by
    intro x y hxy
    have hTime : x.1.1 = y.1.1 := congrArg (fun p : T × ℝ => p.1) hxy
    have hLabel : Λ x.1.1 x.1.2 = Λ y.1.1 y.1.2 := congrArg (fun p : T × ℝ => p.2) hxy
    apply Subtype.ext
    refine Prod.ext hTime (hInject x.1.1 x.2.1 x.2.2 y.2.2 ?_)
    exact hLabel.trans (congrArg (fun t => Λ t y.1.2) hTime.symm)
  let _ : CompactSpace (D ×ˢ K) := isCompact_iff_compactSpace.mp (hD.prod hK)
  have hEmbed := (hf.isClosedEmbedding hfInject).isEmbedding
  let inverse : signedChartImage D K Λ → (D ×ˢ K) := fun z =>
    ⟨(z.1.1, S z.1.1 z.1.2), ⟨z.2.1, (hInv _ z.2.1 _ z.2.2).1⟩⟩
  have hComp : f ∘ inverse = (Subtype.val : signedChartImage D K Λ → T × ℝ) := by
    funext z
    exact Prod.ext rfl (hInv _ z.2.1 _ z.2.2).2
  have hInverse : Continuous inverse := by
    apply hEmbed.continuous_iff.mpr
    rw [hComp]
    exact continuous_subtype_val
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hInverse)

/-- Joint continuity of the recovered label on the moving signed chart. -/
theorem continuousOn_signedInverse {T X : Type*} [TopologicalSpace T] [T2Space T] [TopologicalSpace X]
    {D : Set T} {K : Set X} {Λ : T → X → ℝ} {S : T → ℝ → X}
    (hD : IsCompact D) (hK : IsCompact K)
    (hΛ : ContinuousOn (fun z : T × X => Λ z.1 z.2) (D ×ˢ K))
    (hInject : ∀ t ∈ D, InjOn (Λ t) K)
    (hInv : ∀ t ∈ D, ∀ y ∈ Λ t '' K, S t y ∈ K ∧ Λ t (S t y) = y) :
    ContinuousOn (fun z : T × ℝ => S z.1 z.2) (signedChartImage D K Λ) :=
  continuous_snd.comp_continuousOn' (continuousOn_signedInverseMap hD hK hΛ hInject hInv)

/-- A fixed-label field pulls back continuously to the actual moving signed
chart by the inverse label. -/
theorem continuousOn_comp_signedInverse {T X Y : Type*} [TopologicalSpace T] [T2Space T] [TopologicalSpace X] [TopologicalSpace Y]
    {D : Set T} {K : Set X} {Λ : T → X → ℝ} {S : T → ℝ → X} {H : T → X → Y}
    (hD : IsCompact D) (hK : IsCompact K)
    (hΛ : ContinuousOn (fun z : T × X => Λ z.1 z.2) (D ×ˢ K))
    (hInject : ∀ t ∈ D, InjOn (Λ t) K)
    (hInv : ∀ t ∈ D, ∀ y ∈ Λ t '' K, S t y ∈ K ∧ Λ t (S t y) = y)
    (hH : ContinuousOn (fun z : T × X => H z.1 z.2) (D ×ˢ K)) :
    ContinuousOn (fun z : T × ℝ => H z.1 (S z.1 z.2)) (signedChartImage D K Λ) :=
  hH.comp' (continuousOn_signedInverseMap hD hK hΛ hInject hInv)
    (fun z hz => ⟨hz.1, (hInv z.1 hz.1 z.2 hz.2).1⟩)

/-- The canonical inverse is continuous on the same moving chart. -/
theorem continuousOn_invFunOn_signedChart {T X : Type*} [TopologicalSpace T] [T2Space T] [TopologicalSpace X] [Nonempty X]
    {D : Set T} {K : Set X} {Λ : T → X → ℝ}
    (hD : IsCompact D) (hK : IsCompact K)
    (hΛ : ContinuousOn (fun z : T × X => Λ z.1 z.2) (D ×ˢ K))
    (hInject : ∀ t ∈ D, InjOn (Λ t) K) :
    ContinuousOn (fun z : T × ℝ => Function.invFunOn (Λ z.1) K z.2) (signedChartImage D K Λ) :=
  continuousOn_signedInverse (S := fun t y => Function.invFunOn (Λ t) K y)
    hD hK hΛ hInject fun t _ _ hy => Function.invFunOn_pos (surjOn_image (Λ t) K hy)


/-- A positive spatial derivative at the recovered endpoint keeps the
signed chart strictly ordered on the fixed compact neck at nearby times. -/
theorem eventually_strictMono_chart {D K : Set ℝ} {t : ℝ} {Λ dΛ : ℝ → ℝ → ℝ}
    (ht : t ∈ D) (hK : IsCompact K) (hConvex : Convex ℝ K)
    (hDeriv : ∀ r ∈ D, ∀ s ∈ K, HasDerivWithinAt (Λ r) (dΛ r s) K s)
    (hJoint : ∀ s ∈ K,
      ContinuousWithinAt (fun z : ℝ × ℝ => dΛ z.1 z.2) (D ×ˢ K) (t, s))
    (hPositive : ∀ s ∈ K, 0 < dΛ t s) :
    ∀ᶠ r in 𝓝[D] t, StrictMonoOn (Λ r) K := by
  have hNear := BootstrapContinuation.eventually_all_lt_of_compact
    (F := fun r s => -dΛ r s) ht hK (fun s hs => (hJoint s hs).neg)
    (fun s hs => neg_lt_zero.mpr (hPositive s hs))
  filter_upwards [self_mem_nhdsWithin, hNear] with r hr hPos
  exact strictMonoOn_of_hasDerivWithinAt_pos hConvex
    (fun s hs => (hDeriv r hr s hs).continuousWithinAt)
    (fun s hs => (hDeriv r hr s (interior_subset hs)).mono interior_subset)
    (fun s hs => neg_lt_zero.mp (hPos s (interior_subset hs)))


end DropFormation.Manuscript.S08.BootstrapContinuationInverse
