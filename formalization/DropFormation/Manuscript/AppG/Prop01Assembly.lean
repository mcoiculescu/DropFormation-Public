import DropFormation.Manuscript.AppG.Prop01HeightRegularity
import DropFormation.Manuscript.AppG.Prop01InverseLift
import DropFormation.Manuscript.AppG.Prop01InverseLabelDerivative
import DropFormation.Manuscript.AppG.Prop01VelocityUniform

/-!
# Exterior convergence in centered volume labels

The singular label is zero in the centered coordinate. The Stokes reduction
supplies the inverse lift and the normalized velocity used here.
-/

namespace DropFormation.Manuscript.AppG.Prop01Assembly

open Filter Function MeasureTheory Set
open scoped NNReal Topology
open Prop01InverseLift Prop01HeightRegularity Prop01LabelLift

noncomputable section

/-- The fields of a classical normalized evolution in volume labels, near its terminal time. -/
structure VolumeEvolution (S L a T : ℝ) where
  H : ℝ → ℝ → ℝ
  Ht : ℝ → ℝ → ℝ
  Z : ℝ → ℝ → ℝ
  V : ℝ → ℝ → ℝ
  h : ℝ → ℝ → ℝ
  Q : ℝ → ℝ → ℝ
  jets : ℝ → ℕ → ℝ → ℝ
  H_joint : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Ioo a T ×ˢ univ)
  Ht_joint : ContinuousOn (fun p : ℝ × ℝ => Ht p.1 p.2) (Ioo a T ×ˢ univ)
  Z_joint : ContinuousOn (fun p : ℝ × ℝ => Z p.1 p.2) (Ioo a T ×ˢ univ)
  V_joint : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (Ioo a T ×ˢ univ)
  H_pos : ∀ t ∈ Ioo a T, ∀ s, 0 < H t s
  H_time : ∀ t ∈ Ioo a T, ∀ s, HasDerivAt (fun u => H u s) (Ht t s) t
  Z_space : ∀ t ∈ Ioo a T, ∀ s, HasDerivAt (Z t) (liftDerivative (H t) s) s
  Z_time : ∀ t ∈ Ioo a T, ∀ s, HasDerivAt (fun u => Z u s) (V t s) t
  Z_shift : ∀ t ∈ Ioo a T, ∀ s, Z t (s + S) = Z t s + L
  H_period : ∀ t ∈ Ioo a T, Function.Periodic (H t) S
  V_period : ∀ t ∈ Ioo a T, Function.Periodic (V t) S
  Q_cont : ∀ t ∈ Ioo a T, Continuous (Q t)
  Q_period : ∀ t ∈ Ioo a T, Function.Periodic (Q t) L
  Q_mean : ∀ t ∈ Ioo a T, (∫ z in 0..L, Q t z) = 0
  graph : ∀ t ∈ Ioo a T, ∀ s, h t (Z t s) = H t s
  V_eq : ∀ t ∈ Ioo a T, ∀ s, V t s = Q t (Z t s) / (Real.pi * h t (Z t s) ^ 2)
  jet_id : ∀ t ∈ Ioo a T, ∀ s j, 1 ≤ j → j ≤ 5 →
    jets t j s = (h t (Z t s)) ^ (j - 1) * iteratedDeriv j (h t) (Z t s)
  jet_exists : ∀ t ∈ Ioo a T, ∀ z j, j < 5 → DifferentiableAt ℝ (iteratedDeriv j (h t)) z

private theorem period_orbit_eq_zero {S : ℝ} (x : ℝ) :
    x ∈ periodicOrbit S 0 ↔ (x : AddCircle S) = 0 := by
  rw [AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa only [zero_add] using hn⟩
  · rintro ⟨n, hn⟩
    exact ⟨n, by simpa only [zero_add] using hn⟩

private theorem isOpen_exterior {L : ℝ} (zStar : ℝ) :
    IsOpen (periodicOrbit L zStar)ᶜ := (isClosed_periodicOrbit _ _).isOpen_compl

set_option maxHeartbeats 900000 in
theorem exterior_limit_centered {S L a T C c p : ℝ} [Fact (0 < S)]
    (hL : 0 < L) (haT : a < T) (hC : 0 < C) (hc : 0 < c) (hp : 2 < p)
    (F : VolumeEvolution S L a T)
    (hBound : ∀ t ∈ Ioo a T, ∀ s, |F.Ht t s| + F.H t s ≤ C)
    (hHeight : ∀ t ∈ Ioo a T, ∀ s : ℝ,
      c * dist (s : AddCircle S) 0 ^ (1 / p : ℝ) ≤ F.H t s)
    (hJets : ∀ J : Set ℝ, IsCompact J → J ⊆ (periodicOrbit S 0)ᶜ →
      ∃ B ≥ 0, ∀ᶠ t in 𝓝[<] T, ∀ s ∈ J, ∀ j, 1 ≤ j → j ≤ 5 → |F.jets t j s| ≤ B) :
    ∃ Z hlim : ℝ → ℝ,
      let U := (periodicOrbit L (Z 0))ᶜ
      StrictMono Z ∧ Continuous Z ∧ (∀ s, Z (s + S) = Z s + L) ∧
      TendstoUniformly F.Z Z (𝓝[<] T) ∧
      Function.Periodic hlim L ∧ (∀ x ∈ U, 0 < hlim x) ∧ ContDiffOn ℝ 4 hlim U ∧
      (∀ j : ℕ, j ≤ 4 → ∀ K : Set ℝ, IsCompact K → K ⊆ U →
        TendstoUniformlyOn (fun t => iteratedDeriv j (F.h t)) (iteratedDeriv j hlim) (𝓝[<] T) K) ∧
      (∀ α : ℝ≥0, 0 < α → α < 1 → ∀ x ∈ U, ∃ W ∈ 𝓝 x, W ⊆ U ∧
        ∃ C : ℝ≥0, HolderOnWith C α (iteratedDeriv 4 hlim) W) ∧
      (∀ K : Set ℝ, IsCompact K → K ⊆ U →
        ∃ B : ℝ, ∀ᶠ t in 𝓝[<] T, ∀ x ∈ K, |F.Q t x / (Real.pi * F.h t x ^ 2)| ≤ B) := by
  have hS : 0 < S := Fact.out
  have hLate : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T := Ioo_mem_nhdsLT haT
  have hSlice (t : ℝ) (ht : t ∈ Ioo a T) : Continuous (F.H t) :=
    continuousOn_univ.mp (F.H_joint.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ => ⟨ht, mem_univ _⟩)
  have hTSlice (t : ℝ) (ht : t ∈ Ioo a T) : Continuous (F.Ht t) :=
    continuousOn_univ.mp (F.Ht_joint.comp (continuous_const.prodMk continuous_id).continuousOn
      fun _ _ => ⟨ht, mem_univ _⟩)
  have hTimeBound (t : ℝ) (ht : t ∈ Ioo a T) (s : ℝ) : |F.Ht t s| ≤ C :=
    (le_add_of_nonneg_right (F.H_pos t ht s).le).trans (hBound t ht s)
  have hUpper (t : ℝ) (ht : t ∈ Ioo a T) (s : ℝ) : F.H t s ≤ C :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans (hBound t ht s)
  have hκ : 0 < (C ^ 2)⁻¹ := by positivity
  have hZBijTime (t : ℝ) (ht : t ∈ Ioo a T) : Bijective (F.Z t) := by
    have hZc := continuous_iff_continuousAt.mpr fun x => (F.Z_space t ht x).continuousAt
    exact lift_bijective hκ hS hL hZc
      (lowerSlope_of_height_derivative (hSlice t ht) (F.H_pos t ht) (hUpper t ht)
        (F.Z_space t ht)) (F.Z_shift t ht)
  have hVMean (t : ℝ) (ht : t ∈ Ioo a T) (s₀ : ℝ) : (∫ s in s₀..s₀ + S, F.V t s) = 0 := by
    have hh : Continuous (F.h t) := continuous_iff_continuousAt.mpr fun z => by
      simpa only [iteratedDeriv_zero] using (F.jet_exists t ht z 0 (by norm_num)).continuousAt
    have hp : ∀ z, 0 < F.h t z := by
      intro z
      obtain ⟨s, rfl⟩ := (hZBijTime t ht).2 z
      exact (F.graph t ht s).symm ▸ F.H_pos t ht s
    have hDs (s : ℝ) : HasDerivAt (F.Z t) ((F.h t (F.Z t s) ^ 2)⁻¹) s := by
      rw [F.graph t ht s]
      exact F.Z_space t ht s
    calc
      _ = ∫ s in s₀..s₀ + S, F.Q t (F.Z t s) / (Real.pi * F.h t (F.Z t s) ^ 2) :=
        intervalIntegral.integral_congr fun s _ => F.V_eq t ht s
      _ = 0 := Prop01Velocity.integral_labelVelocity_eq_zero hh hp (F.Q_cont t ht)
        (F.Q_period t ht) (F.Q_mean t ht) hDs (F.Z_shift t ht) s₀
  obtain ⟨Hlim, hHlimC, hHlim⟩ := height_uniform_of_bounded_time_derivative haT hC.le
    hSlice F.H_time hTimeBound
  have hLower : ∀ᶠ t in 𝓝[<] T, ∀ s ∈ Icc (-(S / 2)) (S / 2),
      c * |s| ^ (1 / p : ℝ) ≤ F.H t s := by
    filter_upwards [hLate] with t ht s hs
    have hsNorm := (AddCircle.norm_coe_eq_abs_iff S hS.ne').mpr
      (by simpa only [abs_of_pos hS] using (abs_le.mpr hs))
    simpa only [dist_zero_right, hsNorm] using hHeight t ht s
  have hHlimPos : ∀ s ∉ periodicOrbit S 0, 0 < Hlim s :=
    height_limit_positive_off_periodicOrbit hS hc (hLate.mono F.H_period) hLower hHlim
  let t₀ := (a + T) / 2
  have ht₀ : t₀ ∈ Ioo a T := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
  let total := ∫ s in (-(S / 2))..(S / 2), F.Z t₀ s
  have hMean : ∀ᶠ t in 𝓝[<] T, (∫ s in (-(S / 2))..(S / 2), F.Z t s) = total := by
    filter_upwards [hLate] with t ht
    apply Prop01InverseLabelDerivative.integral_inverseLabel_eq_of_velocityMeanZero
      (show -(S / 2) ≤ S / 2 by linarith) ht ht₀ F.Z_joint F.V_joint F.Z_time
    intro τ hτ
    simpa only [show -(S / 2) + S = S / 2 by ring] using hVMean τ hτ (-(S / 2))
  obtain ⟨Z, hZC, hZS, hZBij, hZShift, hZlim, hInvlim⟩ :=
    lift_and_inverse_uniform_of_height (Hlim := Hlim) hS hL hC hc hp
      (hLate.mono hSlice) hHlimC (hLate.mono F.H_pos) (hLate.mono hUpper) hLower
      (fun s _ => hHlim.tendsto_at s) (hLate.mono F.Z_space) hMean (hLate.mono F.Z_shift)
  let U := (periodicOrbit L (Z 0))ᶜ
  let hlim := Hlim ∘ invFun Z
  have hHlimP (s : ℝ) : Hlim (s + S) = Hlim s :=
    tendsto_nhds_unique (hHlim.tendsto_at (s + S))
      ((hHlim.tendsto_at s).congr' (hLate.mono fun t ht => (F.H_period t ht s).symm))
  have hLimPeriod : Function.Periodic hlim L := by
    intro x
    change Hlim (invFun Z (x + L)) = Hlim (invFun Z x)
    rw [inverse_shift hZBij hZShift, hHlimP]
  have hRecover (t : ℝ) (ht : t ∈ Ioo a T) (x : ℝ) :
      F.h t x = F.H t (invFun (F.Z t) x) := by
    have hh := F.graph t ht (invFun (F.Z t) x)
    rwa [rightInverse_invFun (hZBijTime t ht).2 x] at hh
  have hExterior (K : Set ℝ) (hK : IsCompact K) (hKU : K ⊆ U) :
      ∃ J : Set ℝ, IsCompact J ∧ J ⊆ (periodicOrbit S 0)ᶜ ∧
        (∀ᶠ t in 𝓝[<] T, invFun (F.Z t) '' K ⊆ J) ∧
        TendstoUniformlyOn F.h hlim (𝓝[<] T) K ∧ (∀ x ∈ K, 0 < hlim x) := by
    obtain ⟨J, hJ, hJOff, _, hJLate, hUni, hPositive⟩ := exterior_compact_height_limit hκ hK hKU
      hZBij hZS hZShift hInvlim hHlim hHlimC hHlimPos
    refine ⟨J, hJ, hJOff, hJLate, ?_, hPositive⟩
    exact hUni.congr (hLate.mono fun t ht x _ => (hRecover t ht x).symm)
  have hPos : ∀ x ∈ U, 0 < hlim x := by
    intro x hx
    obtain ⟨_, _, _, _, _, hPos⟩ := hExterior {x} isCompact_singleton
      (Set.singleton_subset_iff.mpr hx)
    exact hPos x (mem_singleton x)
  have hOpen : IsOpen U := isOpen_exterior _
  have hLoc : TendstoLocallyUniformlyOn F.h hlim (𝓝[<] T) U :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hOpen).mpr fun K hKU hK =>
      let ⟨_, _, _, _, hu, _⟩ := hExterior K hK hKU
      hu
  have hBoundEulerian (x y : ℝ) (_ : x < y) (hxy : Icc x y ⊆ U) :
      ∃ M ≥ 0, ∀ᶠ t in 𝓝[<] T, ∀ z ∈ Icc x y, ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
        |iteratedDeriv j (F.h t) z| ≤ M := by
    obtain ⟨J, hJ, hJO, hPull, hCon, hpI⟩ := hExterior (Icc x y) isCompact_Icc hxy
    have hHlimContinuous : Continuous hlim := hHlimC.comp (inverse_lipschitz hκ hZS hZBij.2).continuous
    obtain ⟨ρ, hρ, hbHeight⟩ := eventually_height_lower_bound_on_compact isCompact_Icc
      hHlimContinuous.continuousOn hpI hCon
    obtain ⟨B, hB, hbJets⟩ := hJets J hJ hJO
    let A (t : ℝ) (j : ℕ) (z : ℝ) := F.jets t j (invFun (F.Z t) z)
    have hA : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ Icc x y, ∀ j : ℕ, 1 ≤ j → j ≤ 5 → |A t j z| ≤ B := by
      filter_upwards [hPull, hbJets] with t ht hj z hz j h₁ h₅
      exact hj _ (ht ⟨z, hz, rfl⟩) j h₁ h₅
    have hId : ∀ᶠ t in 𝓝[<] T, ∀ z ∈ Icc x y, ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
        A t j z = F.h t z ^ (j - 1) * iteratedDeriv j (F.h t) z := by
      filter_upwards [hLate] with t ht z _ j h₁ h₅
      have hh := F.jet_id t ht (invFun (F.Z t) z) j h₁ h₅
      rwa [rightInverse_invFun (hZBijTime t ht).2 z] at hh
    exact eulerian_derivative_bounds_of_scaled_jets hρ hB hbHeight hA hId
  obtain ⟨hC4, hConv, hHolder⟩ := exterior_c4_local_on_open hOpen
    (fun _ _ _ _ => hLate.mono fun t ht z _ j hj => F.jet_exists t ht z j hj)
    hBoundEulerian hLoc
  refine ⟨Z, hlim, hZS.strictMono hκ, hZC, hZShift, hZlim, hLimPeriod, hPos, hC4, hConv, hHolder, ?_⟩
  intro K hK hKU
  obtain ⟨J, hJ, hJO, hPull, _, _⟩ := hExterior K hK hKU
  have hJAway (s : ℝ) (hs : s ∈ J) : (s : AddCircle S) ≠ 0 :=
    fun hs₀ => hJO hs ((period_orbit_eq_zero s).mpr hs₀)
  obtain ⟨B, hB⟩ := Prop01VelocityUniform.exists_uniform_exteriorVelocityBound hC.le hc hp 0 hJ hJAway
  refine ⟨B, ?_⟩
  filter_upwards [hLate, hPull] with t ht hP x hx
  have hd (s : ℝ) : HasDerivAt (F.V t) (-(2 * ((F.H t s ^ 3)⁻¹ * F.Ht t s))) s :=
    Prop01InverseLabelDerivative.hasDerivAt_inverseLabelVelocity
      (Z := fun y τ => F.Z τ y) (V := fun y τ => F.V τ y) ht F.H_joint F.Ht_joint
      (fun s τ hτ => F.H_pos τ hτ s) (fun s τ hτ => F.H_time τ hτ s)
      (fun s τ hτ => F.Z_space τ hτ s) (F.Z_time t ht) s
  have hVelocity := hB (hSlice t ht) (hTSlice t ht) (F.H_pos t ht) (F.V_period t ht) hd
    (hVMean t ht) (hTimeBound t ht) (hHeight t ht) _ (hP ⟨x, hx, rfl⟩)
  rwa [F.V_eq t ht, rightInverse_invFun (hZBijTime t ht).2 x] at hVelocity

end

end DropFormation.Manuscript.AppG.Prop01Assembly
