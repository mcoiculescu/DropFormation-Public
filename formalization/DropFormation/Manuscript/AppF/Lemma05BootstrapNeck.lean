import DropFormation.Manuscript.AppF.Lemma05ChartGeometry
import DropFormation.Manuscript.S08.BootstrapContinuationNeck

/-!
# The physical neck fields of the continuation record

The inverse derivatives use the closed signed interval. The core derivatives
are those of the height in the normalized displacement coordinate on the
real label lift.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Lemma05BootstrapNeck

open Filter Function Set
open scoped ContDiff Topology
open Lemma05ChartGeometry Lemma05InverseTime Lemma05SpatialJets
open Lemma06ChartLimit (signedChart signedChart_at_minimum)
open S08.BootstrapContinuationChart (chartGraph)

def signedForward (δ : ℝ) (H : ℝ → ℝ → ℝ) (center mass : ℝ → ℝ) (t s : ℝ) : ℝ :=
  signedChart δ (center t) (H t s / mass t) s

def signedLeft (δ : ℝ) (H : ℝ → ℝ → ℝ) (center mass : ℝ → ℝ) (a : ℝ) (t : ℝ) : ℝ :=
  signedForward δ H center mass t a

def signedRight (δ : ℝ) (H : ℝ → ℝ → ℝ) (center mass : ℝ → ℝ) (b : ℝ) (t : ℝ) : ℝ :=
  signedForward δ H center mass t b

def rawNeckInverse (δ : ℝ) (H : ℝ → ℝ → ℝ) (center mass : ℝ → ℝ) (a b t : ℝ) : ℝ → ℝ :=
  invFunOn (signedForward δ H center mass t) (Icc a b)

def normalizedNeckInverse (δ : ℝ) (H : ℝ → ℝ → ℝ) (center mass length : ℝ → ℝ)
    (a b t y : ℝ) : ℝ :=
  (rawNeckInverse δ H center mass a b t y - center t) / length t

def signedInverseJet (δ : ℝ) (H : ℝ → ℝ → ℝ) (center mass length : ℝ → ℝ)
    (a b : ℝ) (j : ℕ) (p : ℝ × ℝ) : ℝ :=
  iteratedDerivWithin j (normalizedNeckInverse δ H center mass length a b p.1)
    (Icc (signedLeft δ H center mass a p.1) (signedRight δ H center mass b p.1)) p.2

def normalizedHeightJet (H : ℝ → ℝ → ℝ) (center mass length : ℝ → ℝ) (j : ℕ)
    (p : ℝ × ℝ) : ℝ :=
  iteratedDeriv j (fun ζ => H p.1 (center p.1 + length p.1 * ζ) / mass p.1) p.2

/-- The positive graph and the regular minimum on a fixed neck in one real lift. -/
structure PhysicalNeckGeometry (D : Set ℝ) (a b : ℝ) (H : ℝ → ℝ → ℝ)
    (center mass length : ℝ → ℝ) : Prop where
  heightJets : JointSpatialJets 6 (fun (t : D) => H t)
  centerContinuous : ContinuousOn center D
  lengthContinuous : ContinuousOn length D
  centerInterior : ∀ t ∈ D, center t ∈ Ioo a b
  mass_eq : ∀ t ∈ D, mass t = H t (center t)
  massPositive : ∀ t ∈ D, 0 < mass t
  lengthPositive : ∀ t ∈ D, 0 < length t
  globalMinimum : ∀ t ∈ D, ∀ s, mass t ≤ H t s
  strictNeckMinimum : ∀ t ∈ D, ∀ s ∈ Icc a b, s ≠ center t → mass t < H t s
  stationary : ∀ t ∈ D, deriv (H t) (center t) = 0
  curvaturePositive : ∀ t ∈ D, 0 < deriv (deriv (H t)) (center t)
  noncritical : ∀ t ∈ D, ∀ s ∈ Icc a b, s ≠ center t → deriv (H t) s ≠ 0

/-- Regularity of the actual chart and the fields used in the neck constraints. -/
structure PhysicalNeckJets (D : Set ℝ) (δ a b : ℝ) (H : ℝ → ℝ → ℝ)
    (center mass length : ℝ → ℝ) : Prop where
  leftContinuous : ContinuousOn (signedLeft δ H center mass a) D
  rightContinuous : ContinuousOn (signedRight δ H center mass b) D
  strictMono : ∀ t ∈ D, StrictMonoOn (signedForward δ H center mass t) (Icc a b)
  signedImage : ∀ t ∈ D, signedForward δ H center mass t '' Icc a b =
    Icc (signedLeft δ H center mass a t) (signedRight δ H center mass b t)
  zeroInterior : ∀ t ∈ D, 0 ∈ Ioo (signedLeft δ H center mass a t) (signedRight δ H center mass b t)
  rawLeftInverse : ∀ t ∈ D, LeftInvOn (rawNeckInverse δ H center mass a b t)
    (signedForward δ H center mass t) (Icc a b)
  rawMapsTo : ∀ t ∈ D, MapsTo (rawNeckInverse δ H center mass a b t)
    (Icc (signedLeft δ H center mass a t) (signedRight δ H center mass b t)) (Icc a b)
  rawRightInverse : ∀ t ∈ D, RightInvOn (rawNeckInverse δ H center mass a b t)
    (signedForward δ H center mass t)
    (Icc (signedLeft δ H center mass a t) (signedRight δ H center mass b t))
  rawContDiff : ∀ t ∈ D, ContDiffOn ℝ 4 (rawNeckInverse δ H center mass a b t)
    (Icc (signedLeft δ H center mass a t) (signedRight δ H center mass b t))
  rawJetsContinuous : ∀ j ≤ 4, ContinuousOn (fun p : ℝ × ℝ =>
    iteratedDerivWithin j (rawNeckInverse δ H center mass a b p.1)
      (Icc (signedLeft δ H center mass a p.1) (signedRight δ H center mass b p.1)) p.2)
    (chartGraph D (signedLeft δ H center mass a) (signedRight δ H center mass b))
  normalizedJetsContinuous : ∀ j ≤ 4, ContinuousOn (signedInverseJet δ H center mass length a b j)
    (chartGraph D (signedLeft δ H center mass a) (signedRight δ H center mass b))
  heightJetsContinuous : ∀ j ≤ 4,
    ContinuousOn (normalizedHeightJet H center mass length j) (D ×ˢ univ)

/-- A joint continuity statement on a time subtype gives continuity on its
corresponding real time domain. -/
theorem continuousOn_of_timeSubtype {D : Set ℝ} {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {A : Set (ℝ × X)} {F : ℝ × X → Y}
    (hA : ∀ p ∈ A, p.1 ∈ D)
    (hF : ContinuousOn (fun p : D × X => F (p.1, p.2))
      {p : D × X | ((p.1 : ℝ), p.2) ∈ A}) : ContinuousOn F A := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  let lift (p : A) : D × X := (⟨p.1.1, hA p p.2⟩, p.1.2)
  have hLift : Continuous lift :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hF.comp_continuous hLift (fun p => p.2)

theorem continuous_physicalNeckJets {D : Set ℝ} {δ a b : ℝ} {H : ℝ → ℝ → ℝ}
    {center mass length : ℝ → ℝ} (hD : IsCompact D) (hδ : 2 < δ) (hab : a < b)
    (hGeometry : PhysicalNeckGeometry D a b H center mass length) :
    PhysicalNeckJets D δ a b H center mass length := by
  let _ : CompactSpace D := isCompact_iff_compactSpace.mp hD
  let X (t : D) (s : ℝ) := H t s / mass t
  let K := Icc a b
  let Λ (t : D) := signedForward δ H center mass t
  let L (t : ℝ) := signedLeft δ H center mass a t
  let R (t : ℝ) := signedRight δ H center mass b t
  let Z (t : D) := rawNeckInverse δ H center mass a b t
  let J (t : D) := Λ t '' K
  have hCenter : Continuous (fun t : D => center t) := hGeometry.centerContinuous.domRestrict
  have hLength : Continuous (fun t : D => length t) := hGeometry.lengthContinuous.domRestrict
  have hMass : Continuous (fun t : D => mass t) :=
    (hGeometry.heightJets.continuous.comp (continuous_id.prodMk hCenter)).congr
      (fun t => (hGeometry.mass_eq t t.2).symm)
  have hInvMass : JointSpatialJets 6 (fun (t : D) (_ : ℝ) => (mass t)⁻¹) :=
    (JointSpatialJets.constant_in_space hMass).inv (fun t _ => (hGeometry.massPositive t t.2).ne')
  have hX : JointSpatialJets 6 X := by
    simpa only [X, div_eq_mul_inv] using hGeometry.heightJets.mul hInvMass
  have hHeight (t : D) (s : ℝ) : 1 ≤ X t s :=
    (le_div_iff₀ (hGeometry.massPositive t t.2)).mpr
      (by simpa only [one_mul] using hGeometry.globalMinimum t t.2 s)
  have hAt (t : D) : X t (center t) = 1 := by
    change H t (center t) / mass t = 1
    rw [← hGeometry.mass_eq t t.2, div_self (hGeometry.massPositive t t.2).ne']
  have hDeriv (t : D) : deriv (X t) = fun s => deriv (H t) s / mass t :=
    funext fun _ => deriv_div_const _
  have hCritical (t : D) : deriv (X t) (center t) = 0 := by
    simp only [hDeriv, hGeometry.stationary t t.2, zero_div]
  have hCurvature (t : D) : 0 < deriv (deriv (X t)) (center t) := by
    rw [hDeriv, deriv_div_const]
    exact div_pos (hGeometry.curvaturePositive t t.2) (hGeometry.massPositive t t.2)
  have hAbove (t : D) (s : ℝ) (hs : s ∈ K) (hsc : s ≠ center t) : 1 < X t s :=
    (lt_div_iff₀ (hGeometry.massPositive t t.2)).mpr
      (by simpa only [one_mul] using hGeometry.strictNeckMinimum t t.2 s hs hsc)
  have hNoncritical (t : D) (s : ℝ) (hs : s ∈ K) (hsc : s ≠ center t) : deriv (X t) s ≠ 0 := by
    rw [hDeriv]
    exact div_ne_zero (hGeometry.noncritical t t.2 s hs hsc) (hGeometry.massPositive t t.2).ne'
  obtain ⟨hForward, Z₀, hZ₀, hZ₀Jet⟩ := signedChart_inverse_jets hδ hab hCenter hX hHeight
    (fun t => Ioo_subset_Icc_self (hGeometry.centerInterior t t.2)) hAt hCritical hCurvature hAbove hNoncritical
  change ContinuousSpatialJetsOn 4 Λ (univ ×ˢ K) at hForward
  have hMono (t : D) : StrictMonoOn (Λ t) K := (hZ₀ t).1
  have hC (t : D) : ContinuousOn (Λ t) K :=
    hForward.continuousOn.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hs => ⟨mem_univ t, hs⟩)
  have hImage (t : D) : J t = Icc (L t) (R t) :=
    (hC t).image_Icc_of_monotoneOn hab.le (hMono t).monotoneOn
  have hImageSubset : {p : D × ℝ | p.2 ∈ Icc (L p.1) (R p.1)} ⊆ {p | p.2 ∈ J p.1} := by
    intro p hp
    change p.2 ∈ J p.1
    rw [hImage p.1]
    exact hp
  have hChartSubset : {p : D × ℝ | ((p.1 : ℝ), p.2) ∈ chartGraph D L R} ⊆
      {p | p.2 ∈ Icc (L p.1) (R p.1)} := fun _ hp => hp.2
  have hLeft (t : D) : LeftInvOn (Z t) (Λ t) K := (hMono t).injOn.leftInvOn_invFunOn
  have hAgree (t : D) : EqOn (Z t) (Z₀ t) (J t) := by
    rintro _ ⟨s, hs, rfl⟩
    exact (hLeft t hs).trans ((hZ₀ t).2.1 hs).symm
  have hRaw (j : ℕ) (hj : j ≤ 4) : ContinuousOn
      (fun p : D × ℝ => iteratedDerivWithin j (Z p.1) (J p.1) p.2) {p | p.2 ∈ J p.1} :=
    (hZ₀Jet j hj).congr (fun p hp => iteratedDerivWithin_congr (hAgree p.1) hp)
  have hNormalized := continuousOn_iteratedDerivWithin_normalizedInverse hCenter hLength
    (fun t => hGeometry.lengthPositive t t.2) hRaw
  have hEnd (s : ℝ) (hs : s ∈ K) : Continuous (fun t : D => Λ t s) :=
    hForward.continuousOn.comp_continuous (continuous_id.prodMk continuous_const)
      (fun t => ⟨mem_univ t, hs⟩)
  have hAffine : JointSpatialJets 6 (fun (t : D) ζ => center t + length t * ζ) :=
    (JointSpatialJets.constant_in_space hCenter).add
      ((JointSpatialJets.constant_in_space hLength).mul JointSpatialJets.spatial_id)
  have hCore := hX.comp hAffine
  refine {
    leftContinuous := continuousOn_iff_continuous_domRestrict.mpr (hEnd a ⟨le_rfl, hab.le⟩)
    rightContinuous := continuousOn_iff_continuous_domRestrict.mpr (hEnd b ⟨hab.le, le_rfl⟩)
    strictMono := fun t ht => hMono ⟨t, ht⟩
    signedImage := fun t ht => hImage ⟨t, ht⟩
    zeroInterior := ?_
    rawLeftInverse := fun t ht => hLeft ⟨t, ht⟩
    rawMapsTo := ?_
    rawRightInverse := ?_
    rawContDiff := ?_
    rawJetsContinuous := ?_
    normalizedJetsContinuous := ?_
    heightJetsContinuous := ?_ }
  · intro t ht
    let q : D := ⟨t, ht⟩
    have hc := hGeometry.centerInterior t ht
    have hZero : Λ q (center t) = 0 := by
      change signedChart δ (center t) (X q (center t)) (center t) = 0
      rw [hAt q, signedChart_at_minimum]
    exact ⟨hZero ▸ hMono q ⟨le_rfl, hab.le⟩ (Ioo_subset_Icc_self hc) hc.1,
      hZero ▸ hMono q (Ioo_subset_Icc_self hc) ⟨hab.le, le_rfl⟩ hc.2⟩
  · intro t ht y hy
    let q : D := ⟨t, ht⟩
    have hyJ : y ∈ J q := by rw [hImage q]; exact hy
    obtain ⟨s, hs, rfl⟩ := hyJ
    change Z q (Λ q s) ∈ K
    rw [hLeft q hs]
    exact hs
  · intro t ht y hy
    let q : D := ⟨t, ht⟩
    have hyJ : y ∈ J q := by rw [hImage q]; exact hy
    obtain ⟨s, hs, rfl⟩ := hyJ
    exact congrArg (Λ q) (hLeft q hs)
  · intro t ht
    let q : D := ⟨t, ht⟩
    change ContDiffOn ℝ 4 (Z q) (Icc (L q) (R q))
    rw [← hImage q]
    exact (hZ₀ q).2.2.2.congr (hAgree q)
  · intro j hj
    apply continuousOn_of_timeSubtype (D := D) (fun _ hp => hp.1)
    have hFun : EqOn
        (fun p : D × ℝ => iteratedDerivWithin j (Z p.1) (Icc (L p.1) (R p.1)) p.2)
        (fun p : D × ℝ => iteratedDerivWithin j (Z p.1) (J p.1) p.2)
        {p | p.2 ∈ Icc (L p.1) (R p.1)} := by
      intro p _
      change iteratedDerivWithin j (Z p.1) (Icc (L p.1) (R p.1)) p.2 =
        iteratedDerivWithin j (Z p.1) (J p.1) p.2
      rw [hImage p.1]
    exact (((hRaw j hj).mono hImageSubset).congr hFun).mono hChartSubset
  · intro j hj
    apply continuousOn_of_timeSubtype (D := D) (fun _ hp => hp.1)
    have hFun : EqOn (fun p : D × ℝ => signedInverseJet δ H center mass length a b j (p.1, p.2))
        (fun p : D × ℝ => iteratedDerivWithin j (fun y => (Z p.1 y - center p.1) / length p.1)
          (J p.1) p.2) {p | p.2 ∈ Icc (L p.1) (R p.1)} := by
      intro p _
      change iteratedDerivWithin j (fun y => (Z p.1 y - center p.1) / length p.1)
        (Icc (L p.1) (R p.1)) p.2 =
          iteratedDerivWithin j (fun y => (Z p.1 y - center p.1) / length p.1) (J p.1) p.2
      rw [hImage p.1]
    exact (((hNormalized j hj).mono hImageSubset).congr hFun).mono hChartSubset
  · intro j hj
    apply continuousOn_of_timeSubtype (D := D) (fun _ hp => hp.1)
    exact (hCore.joint j (hj.trans (by decide : 4 ≤ 6))).continuousOn

/-- The residual uses the exact signed and normalized-height jets on the
fixed compact parameter interval of the first-exit argument. -/
theorem PhysicalNeckJets.continuousOn_neckResidual {D : Set ℝ} {δ a b V xStar cutoff radius : ℝ}
    {H : ℝ → ℝ → ℝ} {center mass length : ℝ → ℝ}
    (hJ : PhysicalNeckJets D δ a b H center mass length)
    (hCoverage : ∀ t ∈ D, signedLeft δ H center mass a t ≤ -cutoff ∧
      -cutoff ≤ cutoff ∧ cutoff ≤ signedRight δ H center mass b t)
    (hRadius : 0 ≤ radius) :
    ContinuousOn (fun p : ℝ × ℝ => S08.BootstrapContinuationNeck.neckResidual
      (signedLeft δ H center mass a) (signedRight δ H center mass b)
      (signedInverseJet δ H center mass length a b 1)
      (signedInverseJet δ H center mass length a b) (normalizedHeightJet H center mass length)
      V xStar cutoff radius p.1 p.2) (D ×ˢ Icc 0 1) :=
  S08.BootstrapContinuationNeck.continuousOn_neckResidual hJ.leftContinuous hJ.rightContinuous
    hCoverage hRadius (hJ.normalizedJetsContinuous 1 (by decide))
    (fun j hj => hJ.normalizedJetsContinuous j hj.2)
    (fun j hj => (hJ.heightJetsContinuous j hj.2).mono (prod_mono_right (subset_univ _)))

/-- A local time collar suffices for continuity within the entire lifespan. -/
theorem continuousWithinAt_of_timeNeighborhood {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {D times : Set ℝ} {K : Set X} {F : ℝ × X → Y} {t : ℝ} {x : X}
    (hF : ContinuousOn F (D ×ˢ K)) (ht : t ∈ D) (hx : x ∈ K) (hD : D ∈ 𝓝[times] t) :
    ContinuousWithinAt F (times ×ˢ K) (t, x) :=
  (hF (t, x) ⟨ht, hx⟩).mono_of_mem_nhdsWithin (nhdsWithin_prod hD self_mem_nhdsWithin)

end DropFormation.Manuscript.AppF.Lemma05BootstrapNeck
