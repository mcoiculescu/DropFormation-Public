import DropFormation.Manuscript.AppF.Lemma05ChartTime
import DropFormation.Manuscript.AppF.Lemma05ChartSlope
import DropFormation.Manuscript.AppF.Lemma05InverseTime
import DropFormation.Manuscript.AppF.Lemma06Regularity
import DropFormation.Manuscript.S08.BootstrapContinuationInverse

/-!
# Signed chart and inverse on the closed neck in Lemma F.5

Time is restricted to a compact neighborhood in the positive evolution
interval. The forward derivatives stay continuous through the critical
label. The inverse derivatives are continuous within each closed image.
-/

namespace DropFormation.Manuscript.AppF.Lemma05ChartGeometry

open Function Set
open scoped ContDiff
open DropFormation.Manuscript.AppF.Lemma05ChartSlope
open DropFormation.Manuscript.AppF.Lemma05ChartTime
open DropFormation.Manuscript.AppF.Lemma05InverseTime
open DropFormation.Manuscript.AppF.Lemma05SpatialJets
open DropFormation.Manuscript.AppF.Lemma06ChartLimit
open DropFormation.Manuscript.S08.BootstrapContinuationInverse

theorem signedChart_inverse_jets {T : Type*} [TopologicalSpace T] [T2Space T]
    [CompactSpace T]
    {δ a b : ℝ} (hδ : 2 < δ) (hab : a < b) {X : T → ℝ → ℝ} {center : T → ℝ}
    (hCenter : Continuous center) (hX : JointSpatialJets 6 X)
    (hHeight : ∀ t s, 1 ≤ X t s) (hLocation : ∀ t, center t ∈ Icc a b)
    (hMin : ∀ t, X t (center t) = 1) (hCritical : ∀ t, deriv (X t) (center t) = 0)
    (hCurvature : ∀ t, 0 < deriv (deriv (X t)) (center t))
    (hAbove : ∀ t s, s ∈ Icc a b → s ≠ center t → 1 < X t s)
    (hNoncritical : ∀ t s, s ∈ Icc a b → s ≠ center t → deriv (X t) s ≠ 0) :
    let K := Icc a b
    let Λ (t : T) (s : ℝ) := signedChart δ (center t) (X t s) s
    let J (t : T) := Λ t '' K
    ContinuousSpatialJetsOn 4 Λ (univ ×ˢ K) ∧
      ∃ Z : T → ℝ → ℝ,
        (∀ t, StrictMonoOn (Λ t) K ∧ LeftInvOn (Z t) (Λ t) K ∧
          RightInvOn (Z t) (Λ t) (J t) ∧ ContDiffOn ℝ 4 (Z t) (J t)) ∧
        ∀ j ≤ 4, ContinuousOn (fun p : T × ℝ => iteratedDerivWithin j (Z p.1) (J p.1) p.2)
          {p | p.2 ∈ J p.1} := by
  let K := Icc a b
  let Λ (t : T) (s : ℝ) := signedChart δ (center t) (X t s) s
  let J (t : T) := Λ t '' K
  let Z (t : T) := invFunOn (Λ t) K
  have hΛ : ContinuousSpatialJetsOn 4 Λ (univ ×ˢ K) :=
    signedChart_continuousSpatialJetsOn hδ hCenter hX hHeight hMin hCritical hCurvature
      (fun p hp hn => hAbove p.1 p.2 hp.2 hn)
  have hSlice (t : T) (s : ℝ) (hs : s ∈ K) : ContDiffAt ℝ 4 (Λ t) s :=
    hΛ.1 (t, s) ⟨mem_univ t, hs⟩
  have hSlope (t : T) (s : ℝ) (hs : s ∈ K) : 0 < deriv (Λ t) s :=
    deriv_signedChart_pos_on hδ ((hX.of_le (k := 2) (by omega)).slices t) (hLocation t)
      (hMin t) (hCritical t) (hCurvature t) (hAbove t) (hNoncritical t) s hs
  have hC (t : T) : ContinuousOn (Λ t) K := fun s hs => (hSlice t s hs).continuousAt.continuousWithinAt
  have hMono (t : T) : StrictMonoOn (Λ t) K :=
    strictMonoOn_of_deriv_pos (convex_Icc a b) (hC t)
      (fun s hs => hSlope t s (interior_subset hs))
  have hImage (t : T) : J t = Icc (Λ t a) (Λ t b) :=
    (hC t).image_Icc_of_monotoneOn hab.le (hMono t).monotoneOn
  have hUnique (t : T) : UniqueDiffOn ℝ (J t) := by
    rw [hImage]
    exact uniqueDiffOn_Icc (hMono t ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab)
  have hLeft (t : T) : LeftInvOn (Z t) (Λ t) K := (hMono t).injOn.leftInvOn_invFunOn
  have hMaps (t : T) : MapsTo (Z t) (J t) K := by
    rintro _ ⟨x, hx, rfl⟩
    exact invFunOn_apply_mem hx
  have hRight (t : T) : RightInvOn (Z t) (Λ t) (J t) := by
    rintro _ ⟨x, hx, rfl⟩
    exact invFunOn_apply_eq hx
  have hZ : ContinuousOn (fun p : T × ℝ => Z p.1 p.2) {p | p.2 ∈ J p.1} := by
    simpa only [signedChartImage, mem_univ, true_and] using
      continuousOn_signedInverse (D := (univ : Set T)) (S := Z) isCompact_univ isCompact_Icc
        hΛ.continuousOn (fun t _ => (hMono t).injOn)
        (fun t _ _ hy => ⟨hMaps t hy, hRight t hy⟩)
  refine ⟨hΛ, Z, fun t => ⟨hMono t, hLeft t, hRight t, ?_⟩, ?_⟩
  · have hCz : ContinuousOn (Z t) (J t) :=
      hZ.comp (continuous_const.prodMk continuous_id).continuousOn (fun _ hy => hy)
    exact contDiffOn_chartInverse (by norm_num) (hMaps t) (hRight t) hCz
      (fun s hs => ⟨hSlice t s hs, (hSlope t s hs).ne'⟩)
  · have hJets : ContinuousSpatialJetsOn 4 Λ {p | p.2 ∈ (fun _ : T => K) p.1} := by
      change ContinuousSpatialJetsOn 4 Λ (Prod.snd ⁻¹' K)
      rwa [← univ_prod]
    exact continuousOn_iteratedDerivWithin_chartInverse hJets (fun t s hs => (hSlope t s hs).ne')
      hUnique hZ hMaps hRight

end DropFormation.Manuscript.AppF.Lemma05ChartGeometry
