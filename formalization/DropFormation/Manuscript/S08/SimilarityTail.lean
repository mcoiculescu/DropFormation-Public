import DropFormation.Manuscript.AppG.Prop01
import DropFormation.Manuscript.AppG.Prop01LateRestriction
import DropFormation.Manuscript.S08.CentreFromFlow
import DropFormation.Manuscript.S08.CentreRadiusLower
import DropFormation.Manuscript.S08.EulerianFromLabels
import DropFormation.Manuscript.S08.VolumeFlowFacts

/-!
# The final similarity step on a normalized Stokes evolution

The finite-order exterior limit fixes the limiting Eulerian point. The
rescaled velocity at the singular label gives the required rate at that
point, and the inverse-label argument gives the Eulerian profile there.
-/

namespace DropFormation.Manuscript.S08.SimilarityTail

open Filter MeasureTheory Set
open scoped Topology
open AppG.Prop01Assembly AppG.Prop01InverseLift

theorem pinchRate_and_similarity_of_volume_asymptotics {S L a T δ C c lengthScale sStar B ω q₀ : ℝ}
    [Fact (0 < S)] [Fact (0 < L)] (ha : a < T) (hδ : 2 < δ) (hδU : δ < 3)
    (hC : 0 < C) (hc : 0 < c) (hScale : 0 < lengthScale) (hB : 0 ≤ B) (hω : 0 < ω)
    (F : VolumeEvolution S L a T) {h : ℝ → AddCircle L → ℝ} {E : ℝ → ℝ → ℝ}
    {m ell tension centre p : ℝ → ℝ} (hLift : F.h = fun t => liftCircle L (h t))
    (hBound : ∀ t ∈ Ioo a T, ∀ s, |F.Ht t s| + F.H t s ≤ C)
    (hEnvelope : ∀ᶠ t in 𝓝[<] T, ∀ s : ℝ,
      c * ((m t / Similarity.chiMin δ) ^ δ + dist (s : AddCircle S) (sStar : AddCircle S)) ^
        (1 / δ : ℝ) ≤ F.H t s)
    (hJets : ∀ J : Set ℝ, IsCompact J → J ⊆ (periodicOrbit S sStar)ᶜ →
      ∃ D ≥ 0, ∀ᶠ t in 𝓝[<] T, ∀ s ∈ J, ∀ j, 1 ≤ j → j ≤ 5 → |F.jets t j s| ≤ D)
    (hEll : ∀ᶠ t in 𝓝[<] T, 0 < ell t)
    (hMass : Tendsto (fun t => m t / (T - t)) (𝓝[<] T) (𝓝 (Similarity.chiMin δ)))
    (hLength : Tendsto (fun t => ell t / (T - t) ^ δ) (𝓝[<] T) (𝓝 lengthScale))
    (hLabel : TendstoLocallyUniformly (fun t y => F.H t (sStar + ell t * y) / m t)
      (Similarity.profile δ hδ) (𝓝[<] T))
    (hE : ∀ᶠ t in 𝓝[<] T, Continuous (E t))
    (hLaw : ∀ᶠ t in 𝓝[<] T, ∀ s, F.Ht t s = (1 / 6 : ℝ) * (1 - (tension t - E t s) / F.H t s))
    (hError : ∀ᶠ t in 𝓝[<] T, ∀ s, |E t s / F.H t s| ≤ B * (min 1 (F.H t s)) ^ (2 * ω))
    (hMin : ∀ᶠ t in 𝓝[<] T, (∀ s, m t ≤ F.H t s) ∧ F.H t (centre t) = m t)
    (hTension : ∀ᶠ t in 𝓝[<] T, p t = (tension t - E t (centre t)) / m t - q₀)
    (hModulation : Tendsto p (𝓝[<] T) (𝓝 0)) :
    HasPinchRate h δ 1 1 T ∧ ∃ Zlim Hlim : ℝ → ℝ,
      let U := (periodicOrbit L (Zlim sStar))ᶜ
      TendstoUniformly F.Z Zlim (𝓝[<] T) ∧
      HasSimilarityLimit h (Similarity.eulerianProfile δ hδ) δ 1 1 T
        (Zlim sStar : AddCircle L) lengthScale ∧
      Function.Periodic Hlim L ∧ (∀ x ∈ U, 0 < Hlim x) ∧
      TendstoLocallyUniformlyOn F.h Hlim (𝓝[<] T) U := by
  have hS : 0 < S := Fact.out
  have hL : 0 < L := Fact.out
  have hLate : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T := Ioo_mem_nhdsLT ha
  have hChi : 0 < Similarity.chiMin δ := by
    unfold Similarity.chiMin
    exact one_div_pos.mpr (mul_pos (by norm_num) (by linarith))
  have hZbij (t : ℝ) (ht : t ∈ Ioo a T) : Function.Bijective (F.Z t) :=
    F.lift_bijective_of_radius_bound ht hS hL hC fun s =>
      (le_add_of_nonneg_left (abs_nonneg _)).trans (hBound t ht s)
  have hm : ∀ᶠ t in 𝓝[<] T, 0 < m t := by
    filter_upwards [hLate, hMin] with t ht hm
    rw [← hm.2]
    exact F.H_pos t ht _
  have hHeight := CentreRadiusLower.eventually_radius_ge_periodicDistance_of_massClock
    (zero_lt_two.trans hδ) hc hChi (hm.mono fun _ ht => ht.le) hEnvelope
  obtain ⟨b, hb, hLateHeight⟩ := (mem_nhdsLT_iff_exists_mem_Ico_Ioo_subset ha).mp hHeight
  let G := F.restrictLeft hb.1
  have hGBound (t : ℝ) (ht : t ∈ Ioo b T) (s : ℝ) : |G.Ht t s| + G.H t s ≤ C :=
    hBound t (Ioo_subset_Ioo_left hb.1 ht) s
  obtain ⟨ρ, hρ, hLower⟩ := CentreRadiusLower.eventually_exists_rescaledRadius_ge_japaneseBracket_of_limits
    hS (zero_lt_two.trans hδ) hc hChi hScale hMass hLength hEnvelope
  have hRate : HasPinchRate h δ 1 1 T := by
    have hRatio := hMass.div_const (Similarity.chiMin δ)
    rw [div_self hChi.ne'] at hRatio
    apply hRatio.congr'
    filter_upwards [hLate, hMin] with t ht hm
    have hEq := F.minimumRadius_eq_of_minimum_label ht (hZbij t ht).2
      (congrFun hLift t) hm.1 hm.2
    simp only [div_self one_ne_zero, mul_one, hEq, div_div, mul_comm (T - t)]
  obtain ⟨Zlim, Hlim, _, _, _, hZlim, hPer, hPos, _, hConv, _, _⟩ :=
    AppG.Prop01.result hL hb.2 hC hc hδ G sStar hGBound (fun t ht => hLateHeight ht) hJets
  let U := (periodicOrbit L (Zlim sStar))ᶜ
  have hU : IsOpen U := (isClosed_periodicOrbit L (Zlim sStar)).isOpen_compl
  have hLoc : TendstoLocallyUniformlyOn F.h Hlim (𝓝[<] T) U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mpr fun K hKU hK => by
      simpa only [iteratedDeriv_zero, G, VolumeEvolution.restrictLeft] using hConv 0 (by norm_num) K hK hKU
  have hData : ∀ᶠ t in 𝓝[<] T, Continuous (F.H t) ∧ Continuous (F.Ht t) ∧ Continuous (E t) ∧
      ∀ s, 0 < F.H t s := by
    filter_upwards [hLate, hE] with t ht hEt
    exact ⟨F.continuous_height ht, F.continuous_heightTime ht, hEt, F.H_pos t ht⟩
  have hVelocity : ∀ᶠ t in 𝓝[<] T, Function.Periodic (F.V t) S ∧
      (∀ s, HasDerivAt (F.V t) (-(2 * ((F.H t s ^ 3)⁻¹ * F.Ht t s))) s) ∧
      (∫ s in sStar..sStar + S, F.V t s) = 0 :=
    hLate.mono fun t ht => ⟨F.V_period t ht, F.hasDerivAt_labelVelocity ht,
      F.labelVelocity_mean_zero ht (hZbij t ht).2 sStar⟩
  have hOffset := CentreFromFlow.centre_position_isLittleO_of_stokes_flow ha hS hδ hδU hChi hρ hB hω
    hm hEll hMass hLength hLabel hLower hData hVelocity hLaw hError (hMin.mono fun _ ht => ht.2)
    hTension hModulation (hZlim.tendsto_at sStar) (fun t ht => F.Z_time t ht sStar)
  have hGraph : ∀ᶠ t in 𝓝[<] T, ∀ s, h t (F.Z t s : AddCircle L) = F.H t s := by
    filter_upwards [hLate] with t ht s
    change liftCircle L (h t) (F.Z t s) = F.H t s
    rw [← congrFun hLift t, F.graph t ht]
  have hHeightMin : ∀ᶠ t in 𝓝[<] T, Continuous (F.H t) ∧ ∀ s, m t ≤ F.H t s := by
    filter_upwards [hLate, hMin] with t ht hmt
    exact ⟨F.continuous_height ht, hmt.1⟩
  have hSim := EulerianFromLabels.hasSimilarityLimit_of_volume_label_asymptotics hδ hScale
    hEll hm hHeightMin (hLate.mono F.Z_space) hGraph hMass hLength hOffset hLabel
  exact ⟨hRate, Zlim, Hlim, hZlim, hSim, hPer, hPos, hLoc⟩

end DropFormation.Manuscript.S08.SimilarityTail
