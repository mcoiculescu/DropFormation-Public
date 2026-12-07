import DropFormation.Manuscript.AppG.Prop01InverseLift
import DropFormation.Manuscript.S08.CentreScaling
import DropFormation.Manuscript.S08.EulerianCoordinateLimit
import DropFormation.Manuscript.S08.EulerianInverseLimit

/-!
# The Eulerian similarity limit from the volume-label limit

The axial derivative of the volume lift identifies the rescaled coordinate
as the integral of the inverse square of the normalized radius.
-/

namespace DropFormation.Manuscript.S08.EulerianFromLabels

open Asymptotics Filter Set
open scoped Topology

theorem scaled_coordinate_eq {H Z : ℝ → ℝ} {m ell sStar zStar scale : ℝ}
    (hH : Continuous H) (hPos : ∀ s, 0 < H s) (hm : 0 < m)
    (hDeriv : ∀ s, HasDerivAt Z (AppG.Prop01LabelLift.liftDerivative H s) s) (y : ℝ) :
    (Z (sStar + ell * y) - zStar) / scale = (Z sStar - zStar) / scale +
      ell / (m ^ 2 * scale) * (∫ x in 0..y, ((H (sStar + ell * x) / m) ^ 2)⁻¹) := by
  let D := AppG.Prop01LabelLift.liftDerivative H
  have hFTC := AppG.Prop01InverseLift.lift_eq_integral_of_height_derivative hH hPos hDeriv
    sStar (sStar + ell * y)
  have hChart : (∫ x in sStar..(sStar + ell * y), D x) =
      ell * (∫ x in 0..y, D (sStar + ell * x)) := by
    simpa only [smul_eq_mul, mul_zero, add_zero] using
      (intervalIntegral.smul_integral_comp_add_mul (f := D) (a := 0) (b := y) ell sStar).symm
  have hRadius (x : ℝ) : D (sStar + ell * x) = (m ^ 2)⁻¹ * ((H (sStar + ell * x) / m) ^ 2)⁻¹ := by
    change (H (sStar + ell * x) ^ 2)⁻¹ = _
    rw [div_pow, inv_div, ← mul_div_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hm.ne'), one_div]
  change Z (sStar + ell * y) = Z sStar + ∫ x in sStar..(sStar + ell * y), D x at hFTC
  rw [hFTC, hChart, intervalIntegral.integral_congr (fun x _ => hRadius x),
    intervalIntegral.integral_const_mul]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

theorem hasSimilarityLimit_of_volume_label_asymptotics {L T δ lengthScale sStar zStar : ℝ}
    (hδ : 2 < δ) (hScale : 0 < lengthScale) {h : ℝ → AddCircle L → ℝ}
    {Z H : ℝ → ℝ → ℝ} {ell m : ℝ → ℝ}
    (hEll : ∀ᶠ t in 𝓝[<] T, 0 < ell t)
    (hm : ∀ᶠ t in 𝓝[<] T, 0 < m t)
    (hH : ∀ᶠ t in 𝓝[<] T, Continuous (H t) ∧ ∀ s, m t ≤ H t s)
    (hZ : ∀ᶠ t in 𝓝[<] T, ∀ s, HasDerivAt (Z t) (AppG.Prop01LabelLift.liftDerivative (H t) s) s)
    (hVolume : ∀ᶠ t in 𝓝[<] T, ∀ s, h t (Z t s : AddCircle L) = H t s)
    (hMass : Tendsto (fun t => m t / (T - t)) (𝓝[<] T) (𝓝 (Similarity.chiMin δ)))
    (hLength : Tendsto (fun t => ell t / (T - t) ^ δ) (𝓝[<] T) (𝓝 lengthScale))
    (hOffset : (fun t => Z t sStar - zStar) =o[𝓝[<] T] fun t => (T - t) ^ (δ - 2))
    (hLabel : TendstoLocallyUniformly (fun t y => H t (sStar + ell t * y) / m t)
      (Similarity.profile δ hδ) (𝓝[<] T)) :
    HasSimilarityLimit h (Similarity.eulerianProfile δ hδ) δ 1 1 T (zStar : AddCircle L) lengthScale := by
  have hHt : ∀ᶠ t in 𝓝[<] T, Continuous (H t) ∧ ∀ s, 0 < H t s := by
    filter_upwards [hH, hm] with t ht htM
    exact ⟨ht.1, fun s => htM.trans_le (ht.2 s)⟩
  have hLift : ∀ᶠ t in 𝓝[<] T, Continuous (Z t) ∧ StrictMono (Z t) := by
    filter_upwards [hZ, hHt] with t ht hPos
    have hD : Differentiable ℝ (Z t) := fun s => (ht s).differentiableAt
    refine ⟨hD.continuous, strictMono_of_deriv_pos fun s => ?_⟩
    rw [(ht s).deriv]
    exact inv_pos.mpr (pow_pos (hPos.2 s) 2)
  have hLate : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
  have hChi : 0 < Similarity.chiMin δ := by
    unfold Similarity.chiMin
    exact one_div_pos.mpr (mul_pos (by norm_num) (by linarith))
  have hPrefactor := EulerianCoordinateLimit.coordinatePrefactor_tendsto hChi hScale
    (hLate.mono fun _ ht => sub_pos.mpr ht) hm hMass hLength
  have hCoord : TendstoLocallyUniformly
      (fun t y => (Z t (sStar + ell t * y) - zStar) / (lengthScale * (T - t) ^ (δ - 2)))
      (Similarity.eulerianCoordinate δ hδ) (𝓝[<] T) := by
    apply tendstoLocallyUniformly_iff_forall_isCompact.mpr
    intro K hK
    obtain ⟨a, ha⟩ := hK.bddBelow
    obtain ⟨b, hb⟩ := hK.bddAbove
    let R := max (max |a| |b|) 1
    have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
    have hSub : K ⊆ Icc (-R) R := by
      intro x hx
      have hAx : a ≤ x := ha hx
      have hBx : x ≤ b := hb hx
      have hRa : |a| ≤ R := (le_max_left _ _).trans (le_max_left _ _)
      have hRb : |b| ≤ R := (le_max_right _ _).trans (le_max_left _ _)
      exact ⟨by linarith only [hRa, neg_abs_le a, hAx],
        hBx.trans ((le_abs_self b).trans hRb)⟩
    have hX : ∀ᶠ t in 𝓝[<] T, ContinuousOn (fun y => H t (sStar + ell t * y) / m t)
        (Icc (-R) R) ∧ ∀ x ∈ Icc (-R) R, 1 ≤ H t (sStar + ell t * x) / m t := by
      filter_upwards [hH, hm] with t ht htM
      exact ⟨((ht.1.comp (continuous_const.add (continuous_const.mul continuous_id))).div_const
        (m t)).continuousOn, fun x _ => (one_le_div htM).mpr (ht.2 _)⟩
    have hUniform := EulerianCoordinateLimit.tendstoUniformlyOn_eulerianCoordinate hR hδ hX
      (tendstoLocallyUniformly_iff_forall_isCompact.mp hLabel _ isCompact_Icc)
      (CentreScaling.normalizedCentreOffset_tendsto_zero (lengthScale := lengthScale) hOffset) hPrefactor
    apply (hUniform.mono hSub).congr
    filter_upwards [hHt, hm, hZ] with t ht htM htZ y _
    rw [mul_assoc]
    exact (scaled_coordinate_eq ht.1 ht.2 htM htZ y).symm
  apply EulerianInverseLimit.hasSimilarityLimit_of_volume_lift_and_scales hδ hScale hEll hm hLift
    hVolume hCoord _ hLabel
  simpa only [div_self one_ne_zero, one_mul] using hMass

end DropFormation.Manuscript.S08.EulerianFromLabels
