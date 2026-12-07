import DropFormation.Definitions.EulerianProfile
import DropFormation.Manuscript.AppG.Prop01InverseLift
import Mathlib.Topology.MetricSpace.Algebra
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The final Eulerian inverse coordinate in §8

The increasing rescaled coordinates need only contain the chosen compact
Eulerian set for late times. The canonical coordinate is onto, and its
inverse is uniformly continuous on a bracket for that set.
-/

namespace DropFormation.Manuscript.S08.EulerianInverseLimit

open Filter Function Set Similarity
open scoped Topology

private theorem continuous_invFun_of_strictMono {Z : ℝ → ℝ}
    (hM : StrictMono Z) (hS : Surjective Z) : Continuous (invFun Z) := by
  let e := StrictMono.orderIsoOfSurjective Z hM hS
  have hEq : (e.symm : ℝ → ℝ) = invFun Z := by
    funext x
    exact hM.injective ((StrictMono.orderIsoOfSurjective_self_symm_apply Z hM hS x).trans
      (rightInverse_invFun hS x).symm)
  rw [← hEq]
  exact e.symm.continuous

private theorem compact_bracket {ι : Type*} {l : Filter ι} {z : ι → ℝ → ℝ} {Z : ℝ → ℝ}
    {K : Set ℝ} (hK : IsCompact K) (hZM : StrictMono Z) (hZS : Surjective Z)
    (hCont : ∀ᶠ t in l, Continuous (z t)) (hMono : ∀ᶠ t in l, StrictMono (z t))
    (hLim : TendstoLocallyUniformly z Z l) :
    ∃ a b : ℝ, a < b ∧ invFun Z '' K ⊆ Icc a b ∧
      (∀ᶠ t in l, ∀ x ∈ K, z t (invFun (z t) x) = x ∧ invFun (z t) x ∈ Icc a b) := by
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt (0 : ℝ) (0 : ℝ)
  obtain ⟨a, ha⟩ := hZS (-R - 1)
  obtain ⟨b, hb⟩ := hZS (R + 1)
  have hab : a < b := hZM.lt_iff_lt.mp (by linarith only [ha, hb, hR])
  have hxBound (x : ℝ) (hx : x ∈ K) : -R ≤ x ∧ x ≤ R := by
    have hx' : dist x 0 ≤ R := hKR hx
    exact abs_le.mp (by simpa only [Real.dist_eq, sub_zero] using hx')
  refine ⟨a, b, hab, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    have hxB := hxBound x hx
    have hI := rightInverse_invFun hZS x
    exact ⟨hZM.le_iff_le.mp (by linarith only [hI, ha, hxB.1]),
      hZM.le_iff_le.mp (by linarith only [hI, hb, hxB.2])⟩
  · have hJ := tendstoLocallyUniformly_iff_forall_isCompact.mp hLim (Icc a b) isCompact_Icc
    filter_upwards [hCont, hMono,
      Metric.tendstoUniformlyOn_iff.mp hJ 1 zero_lt_one] with t hCt hMt hNear x hx
    have hxB := hxBound x hx
    have ha' : |Z a - z t a| < 1 := by
      simpa only [Real.dist_eq] using hNear a (left_mem_Icc.mpr hab.le)
    have hb' : |Z b - z t b| < 1 := by
      simpa only [Real.dist_eq] using hNear b (right_mem_Icc.mpr hab.le)
    have hx' : x ∈ Icc (z t a) (z t b) := ⟨by linarith only [(abs_lt.mp ha').1, ha, hxB.1],
      by linarith only [(abs_lt.mp hb').2, hb, hxB.2]⟩
    obtain ⟨y, hy, hxy⟩ := intermediate_value_Icc hab.le hCt.continuousOn hx'
    have hEq : invFun (z t) x = y := by
      rw [← hxy, leftInverse_invFun hMt.injective]
    exact ⟨invFun_eq ⟨y, hxy⟩, hEq.symm ▸ hy⟩

/-- The inverse maps converge uniformly on a fixed compact Eulerian set.
Their arguments, including every late preimage, share a compact label
interval on which the coordinate convergence can be used. -/
theorem inverse_uniform_on_compact {ι : Type*} {l : Filter ι} {z : ι → ℝ → ℝ} {Z : ℝ → ℝ}
    {K : Set ℝ} (hK : IsCompact K) (hZM : StrictMono Z) (hZS : Surjective Z)
    (hZC : Continuous Z) (hCont : ∀ᶠ t in l, Continuous (z t))
    (hMono : ∀ᶠ t in l, StrictMono (z t)) (hLim : TendstoLocallyUniformly z Z l) :
    ∃ J : Set ℝ, IsCompact J ∧ invFun Z '' K ⊆ J ∧
      (∀ᶠ t in l, ∀ x ∈ K, z t (invFun (z t) x) = x ∧ invFun (z t) x ∈ J) ∧
      TendstoUniformlyOn (fun t => invFun (z t)) (invFun Z) l K := by
  obtain ⟨a, b, _, hJlim, hJlate⟩ := compact_bracket hK hZM hZS hCont hMono hLim
  let J := Icc a b
  have hJ : IsCompact J := isCompact_Icc
  refine ⟨J, hJ, hJlim, hJlate, ?_⟩
  have hCoord := tendstoLocallyUniformly_iff_forall_isCompact.mp hLim J hJ
  have hImage : IsCompact (Z '' J) := hJ.image hZC
  have hInvCont := continuous_invFun_of_strictMono hZM hZS
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨ρ, hρ, hNear⟩ := Metric.uniformContinuousOn_iff.mp
    (hImage.uniformContinuousOn_of_continuous hInvCont.continuousOn) ε hε
  filter_upwards [hJlate, Metric.tendstoUniformlyOn_iff.mp hCoord ρ hρ] with t ht hClose x hx
  have hxImage : x ∈ Z '' J := ⟨invFun Z x, hJlim ⟨x, hx, rfl⟩, rightInverse_invFun hZS x⟩
  have htx := ht x hx
  have hvImage : Z (invFun (z t) x) ∈ Z '' J := ⟨invFun (z t) x, htx.2, rfl⟩
  have hDist := hClose (invFun (z t) x) htx.2
  rw [htx.1, dist_comm] at hDist
  have hOut := hNear x hxImage (Z (invFun (z t) x)) hvImage hDist
  rwa [leftInverse_invFun hZM.injective] at hOut

theorem locallyUniformly_of_centered_intervals {ι : Type*} {l : Filter ι} {z : ι → ℝ → ℝ}
    {Z : ℝ → ℝ} (h : ∀ R > 0, TendstoUniformlyOn z Z l (Icc (-R) R)) :
    TendstoLocallyUniformly z Z l := by
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  obtain ⟨R, hR, hKR⟩ := hK.isBounded.subset_closedBall_lt (0 : ℝ) (0 : ℝ)
  apply (h R hR).mono
  intro x hx
  have hx' : dist x 0 ≤ R := hKR hx
  exact abs_le.mp (by simpa only [Real.dist_eq, sub_zero] using hx')

/-- The normalized label profiles are multiplied by the minimum-radius
ratio before passing to Eulerian coordinates. -/
theorem normalized_label_height_limit {ι : Type*} {l : Filter ι} {χt : ι → ℝ}
    {X : ι → ℝ → ℝ} {δ : ℝ} (hδ : 2 < δ)
    (hχ : Tendsto χt l (𝓝 (chiMin δ))) (hX : TendstoLocallyUniformly X (profile δ hδ) l) :
    TendstoLocallyUniformly (fun t y => χt t * X t y)
      (fun y => chiMin δ * profile δ hδ y) l := by
  have hχ' : TendstoUniformly (fun t (_ : ℝ) => χt t) (fun _ => chiMin δ) l :=
    hχ.tendstoUniformly_const
  exact hχ'.tendstoLocallyUniformly.mul₀ hX continuous_const (continuous_profile δ hδ)

/-- Compose with the inverse of the rescaled coordinate to obtain the exact
Eulerian similarity profile fixed by Theorem 1.1. -/
theorem eulerian_profile_uniform_on_compact {ι : Type*} {l : Filter ι} {z P : ι → ℝ → ℝ}
    {δ : ℝ} (hδ : 2 < δ) {K : Set ℝ} (hK : IsCompact K)
    (hCont : ∀ᶠ t in l, Continuous (z t)) (hMono : ∀ᶠ t in l, StrictMono (z t))
    (hZ : TendstoLocallyUniformly z (eulerianCoordinate δ hδ) l)
    (hP : TendstoLocallyUniformly P (fun y => chiMin δ * profile δ hδ y) l) :
    (∀ᶠ t in l, ∀ x ∈ K, z t (invFun (z t) x) = x) ∧
      TendstoUniformlyOn (fun t x => P t (invFun (z t) x)) (eulerianProfile δ hδ) l K := by
  let Z := eulerianCoordinate δ hδ
  have hS : Surjective Z := surjective_eulerianCoordinate δ hδ
  obtain ⟨J, hJ, hJlim, hJlate, hInv⟩ := inverse_uniform_on_compact hK
    (strictMono_eulerianCoordinate δ hδ) hS (continuous_eulerianCoordinate δ hδ) hCont hMono hZ
  refine ⟨hJlate.mono (fun t ht x hx => (ht x hx).1), ?_⟩
  have hMap : ∀ᶠ t in l, invFun (z t) '' K ⊆ J := by
    filter_upwards [hJlate] with t ht
    rintro _ ⟨x, hx, rfl⟩
    exact (ht x hx).2
  have hPcont : Continuous (fun y => chiMin δ * profile δ hδ y) :=
    continuous_const.mul (continuous_profile δ hδ)
  have hComp := AppG.Prop01InverseLift.uniform_height_in_inverse_coordinates hJ
    hPcont.continuousOn hJlim hMap (tendstoLocallyUniformly_iff_forall_isCompact.mp hP J hJ) hInv
  have hEq : (fun y => chiMin δ * profile δ hδ y) ∘ invFun Z = eulerianProfile δ hδ := by
    funext x
    have h := isEulerianProfile δ hδ (invFun Z x)
    change eulerianProfile δ hδ (Z (invFun Z x)) = chiMin δ * profile δ hδ (invFun Z x) at h
    rw [rightInverse_invFun hS x] at h
    exact h.symm
  rwa [hEq] at hComp

/-- The last substitution in §8 gives the precise similarity-limit
condition of Theorem 1.1. -/
theorem hasSimilarityLimit_of_rescaled_label_profile {L T δ γ η scale : ℝ} (hδ : 2 < δ)
    {h : ℝ → AddCircle L → ℝ} {zStar : AddCircle L} {z P : ℝ → ℝ → ℝ}
    (hCont : ∀ᶠ t in 𝓝[<] T, Continuous (z t)) (hMono : ∀ᶠ t in 𝓝[<] T, StrictMono (z t))
    (hZ : TendstoLocallyUniformly z (eulerianCoordinate δ hδ) (𝓝[<] T))
    (hP : TendstoLocallyUniformly P (fun y => chiMin δ * profile δ hδ y) (𝓝[<] T))
    (hRescale : ∀ᶠ t in 𝓝[<] T, ∀ y,
      h t (zStar + ((scale * Real.rpow (T - t) (beta δ) * z t y : ℝ) : AddCircle L)) /
        ((γ / η) * (T - t)) = P t y) :
    HasSimilarityLimit h (eulerianProfile δ hδ) δ γ η T zStar scale := by
  intro K _
  obtain ⟨hRight, hLim⟩ := eulerian_profile_uniform_on_compact hδ
    (K := Icc (-K) K) isCompact_Icc hCont hMono hZ hP
  apply hLim.congr
  filter_upwards [hRight, hRescale] with t ht hScale
  intro x hx
  have hi := hScale (invFun (z t) x)
  rw [ht x hx] at hi
  exact hi.symm

theorem hasSimilarityLimit_of_volume_lift {L T δ γ η scale sStar zStar : ℝ} (hδ : 2 < δ)
    (hScale : 0 < scale) {h : ℝ → AddCircle L → ℝ} {Z H : ℝ → ℝ → ℝ} {ell : ℝ → ℝ}
    (hell : ∀ᶠ t in 𝓝[<] T, 0 < ell t)
    (hLift : ∀ᶠ t in 𝓝[<] T, Continuous (Z t) ∧ StrictMono (Z t))
    (hVolume : ∀ᶠ t in 𝓝[<] T, ∀ s, h t (Z t s : AddCircle L) = H t s)
    (hCoord : TendstoLocallyUniformly
      (fun t y => (Z t (sStar + ell t * y) - zStar) / (scale * Real.rpow (T - t) (beta δ)))
      (eulerianCoordinate δ hδ) (𝓝[<] T))
    (hHeight : TendstoLocallyUniformly
      (fun t y => H t (sStar + ell t * y) / ((γ / η) * (T - t)))
      (fun y => chiMin δ * profile δ hδ y) (𝓝[<] T)) :
    HasSimilarityLimit h (eulerianProfile δ hδ) δ γ η T (zStar : AddCircle L) scale := by
  let A := fun t => scale * Real.rpow (T - t) (beta δ)
  let z := fun t y => (Z t (sStar + ell t * y) - zStar) / A t
  let P := fun t y => H t (sStar + ell t * y) / ((γ / η) * (T - t))
  have hLate : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
  have hA : ∀ᶠ t in 𝓝[<] T, 0 < A t :=
    hLate.mono fun _ ht => mul_pos hScale (Real.rpow_pos_of_pos (sub_pos.mpr ht) _)
  have hCont : ∀ᶠ t in 𝓝[<] T, Continuous (z t) := hLift.mono fun t ht =>
    (((ht.1.comp (continuous_const.add (continuous_const.mul continuous_id))).sub
      continuous_const).div_const (A t))
  have hMono : ∀ᶠ t in 𝓝[<] T, StrictMono (z t) := by
    filter_upwards [hLift, hell, hA] with t ht hlt hat x y hxy
    have hs : sStar + ell t * x < sStar + ell t * y := by
      linarith only [mul_lt_mul_of_pos_left hxy hlt]
    exact (div_lt_div_iff_of_pos_right hat).mpr (sub_lt_sub_right (ht.2 hs) zStar)
  apply hasSimilarityLimit_of_rescaled_label_profile hδ hCont hMono hCoord hHeight
  filter_upwards [hVolume, hA] with t ht hat y
  change h t ((zStar : AddCircle L) + ((A t * z t y : ℝ) : AddCircle L)) /
    ((γ / η) * (T - t)) = P t y
  have hReal : zStar + A t * z t y = Z t (sStar + ell t * y) := by
    change zStar + A t * ((Z t (sStar + ell t * y) - zStar) / A t) = _
    rw [mul_comm (A t), div_mul_cancel₀ _ hat.ne']
    ring
  rw [← AddCircle.coe_add, hReal, ht]

theorem hasSimilarityLimit_of_volume_lift_and_scales {L T δ γ η scale sStar zStar : ℝ} (hδ : 2 < δ)
    (hScale : 0 < scale) {h : ℝ → AddCircle L → ℝ} {Z H : ℝ → ℝ → ℝ} {ell m : ℝ → ℝ}
    (hell : ∀ᶠ t in 𝓝[<] T, 0 < ell t) (hm : ∀ᶠ t in 𝓝[<] T, 0 < m t)
    (hLift : ∀ᶠ t in 𝓝[<] T, Continuous (Z t) ∧ StrictMono (Z t))
    (hVolume : ∀ᶠ t in 𝓝[<] T, ∀ s, h t (Z t s : AddCircle L) = H t s)
    (hCoord : TendstoLocallyUniformly
      (fun t y => (Z t (sStar + ell t * y) - zStar) / (scale * Real.rpow (T - t) (beta δ)))
      (eulerianCoordinate δ hδ) (𝓝[<] T))
    (hRatio : Tendsto (fun t => m t / ((γ / η) * (T - t))) (𝓝[<] T) (𝓝 (chiMin δ)))
    (hLabel : TendstoLocallyUniformly (fun t y => H t (sStar + ell t * y) / m t)
      (profile δ hδ) (𝓝[<] T)) :
    HasSimilarityLimit h (eulerianProfile δ hδ) δ γ η T (zStar : AddCircle L) scale := by
  apply hasSimilarityLimit_of_volume_lift hδ hScale hell hLift hVolume hCoord
  have hProd := normalized_label_height_limit hδ hRatio hLabel
  apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
  intro K hK
  apply (tendstoLocallyUniformly_iff_forall_isCompact.mp hProd K hK).congr
  filter_upwards [hm] with t ht y _
  calc
    _ = (H t (sStar + ell t * y) / m t * m t) / ((γ / η) * (T - t)) := by ring
    _ = _ := by rw [div_mul_cancel₀ _ ht.ne']

end DropFormation.Manuscript.S08.EulerianInverseLimit
