import DropFormation.Manuscript.AppC.Lemma02EnergyGeometry
import DropFormation.Manuscript.AppC.Lemma02Iteration
import DropFormation.Manuscript.AppC.Lemma02Stress
import DropFormation.Manuscript.AppC.Lemma02WeakRamp
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Assembly of the tube decay estimate from slab bounds

The local estimates for the translated velocity and pressure enter through
the two enlarged-ramp bounds. The weak stress identity enters through
tests with smooth axial cutoffs times the velocity.
-/

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

namespace DropFormation.Manuscript.AppC.Lemma02DecayFromSlabs

open Lemma02Ramp Lemma02RampCancellation Lemma02EnergyGeometry
open Lemma02Stress Lemma02WeakRamp Lemma02Iteration
open DropFormation.Manuscript.S02.Prop01Balance (sectionPoint)

noncomputable def stressColumn (p : Cartesian → ℝ)
    (A : Cartesian → Cartesian →L[ℝ] Cartesian) (x : Cartesian) : Cartesian :=
  stress 1 (p x) (A x) (EuclideanSpace.single 2 1)

theorem abs_ramp_pairing_le_of_local_estimates
    {h : ℝ → ℝ} (hh : Measurable h) {J K : Set ℝ} (hJ : MeasurableSet J)
    (hJK : rampSlab h J ⊆ rampSlab h K)
    {w : Cartesian → Cartesian} {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    {c P V : ℝ}
    (hPair : IntegrableOn (fun x => ⟪stressColumn p A x, w x - c • EuclideanSpace.single 2 1⟫_ℝ)
      (rampSlab h J))
    (hF : IntegrableOn (fun x => strainDensity (A x)) (rampSlab h K))
    (hP : IntegrableOn (fun x => p x ^ 2) (rampSlab h K))
    (hV : IntegrableOn (fun x => ‖w x - c • EuclideanSpace.single 2 1‖ ^ 2) (rampSlab h K))
    (hPBound : (∫ x in rampSlab h K, p x ^ 2) ≤
      P * ∫ x in rampSlab h K, strainDensity (A x))
    (hVBound : (∫ x in rampSlab h K, ‖w x - c • EuclideanSpace.single 2 1‖ ^ 2) ≤
      V * ∫ x in rampSlab h K, strainDensity (A x)) :
    |∫ x in rampSlab h J, ⟪stressColumn p A x, w x - c • EuclideanSpace.single 2 1⟫_ℝ| ≤
      (4 + P + V / 2) * ∫ x in rampSlab h K, strainDensity (A x) := by
  let L := rampSlab h J
  let U := rampSlab h K
  let f (x : Cartesian) := strainDensity (A x)
  let z (x : Cartesian) := w x - c • EuclideanSpace.single 2 1
  let F (x : Cartesian) := ⟪stressColumn p A x, z x⟫_ℝ
  let B (x : Cartesian) := 4 * f x + p x ^ 2 + (1 / 2) * ‖z x‖ ^ 2
  have hBound (x : Cartesian) : |F x| ≤ B x := by
    have hStress := stressColumn_sq_le (p x) (A x)
    have hPairing := abs_real_inner_le_norm (stressColumn p A x) (z x)
    have hYoung := sq_nonneg (‖stressColumn p A x‖ - ‖z x‖)
    change ‖stressColumn p A x‖ ^ 2 ≤ 8 * f x + 2 * p x ^ 2 at hStress
    change |F x| ≤ ‖stressColumn p A x‖ * ‖z x‖ at hPairing
    change |F x| ≤ 4 * f x + p x ^ 2 + (1 / 2) * ‖z x‖ ^ 2
    nlinarith only [hStress, hPairing, hYoung]
  have hLU : L ⊆ U := hJK
  have hB : IntegrableOn B U := ((hF.const_mul 4).add hP).add (hV.const_mul (1 / 2))
  have hB₀ (x : Cartesian) : 0 ≤ B x := by
    have hf₀ := strainDensity_nonneg (A x)
    change 0 ≤ 4 * f x + p x ^ 2 + (1 / 2) * ‖z x‖ ^ 2
    exact add_nonneg (add_nonneg (mul_nonneg (by norm_num) hf₀) (sq_nonneg _))
      (mul_nonneg (by norm_num) (sq_nonneg _))
  calc
    _ ≤ ∫ x in L, |F x| := abs_integral_le_integral_abs
    _ ≤ ∫ x in L, B x := setIntegral_mono_on hPair.abs (hB.mono_set hLU)
      (measurableSet_rampSlab hh hJ) (fun x _ => hBound x)
    _ ≤ ∫ x in U, B x := setIntegral_mono_set hB (Eventually.of_forall hB₀) (LE.le.eventuallyLE hLU)
    _ = 4 * (∫ x in U, f x) + (∫ x in U, p x ^ 2) + (1 / 2) * ∫ x in U, ‖z x‖ ^ 2 := by
      have hFirst : Integrable (fun x => 4 * f x) (volume.restrict U) := hF.const_mul 4
      have hLast : Integrable (fun x => (1 / 2) * ‖z x‖ ^ 2) (volume.restrict U) :=
        hV.const_mul (1 / 2)
      have hSplit : (∫ x in U, 4 * f x + p x ^ 2) =
          (∫ x in U, 4 * f x) + (∫ x in U, p x ^ 2) := integral_add hFirst hP
      have hSum : (∫ x in U, B x) = (∫ x in U, 4 * f x + p x ^ 2) +
          ∫ x in U, (1 / 2) * ‖z x‖ ^ 2 := integral_add (hFirst.add hP) hLast
      rw [hSplit, integral_const_mul, integral_const_mul] at hSum
      exact hSum
    _ ≤ _ := by
      change _ ≤ (4 + P + V / 2) * ∫ x in U, f x
      change (∫ x in U, p x ^ 2) ≤ P * ∫ x in U, f x at hPBound
      change (∫ x in U, ‖z x‖ ^ 2) ≤ V * ∫ x in U, f x at hVBound
      linarith only [hPBound, hVBound]

/-- A unit ramp lies in the local radius slab, which lies in its one-unit enlargement. -/
theorem abs_unit_ramp_pairing_le_of_radiusSlab_estimates
    {h : ℝ → ℝ} (hh : Measurable h) {u : ℝ}
    (hRadiusLower : 1 / 2 ≤ h (u + 1 / 2)) (hRadiusUpper : h (u + 1 / 2) ≤ 3 / 2)
    {w : Cartesian → Cartesian} {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    {c P V : ℝ} (hP₀ : 0 ≤ P) (hV₀ : 0 ≤ V)
    (hPair : IntegrableOn (fun x => ⟪stressColumn p A x, w x - c • EuclideanSpace.single 2 1⟫_ℝ)
      (rampSlab h (Ioo u (u + 1))))
    (hF : IntegrableOn (fun x => strainDensity (A x)) (rampSlab h (Ioo (u - 1) (u + 2))))
    (hP : IntegrableOn (fun x => p x ^ 2) (radiusSlab h (u + 1 / 2)))
    (hV : IntegrableOn (fun x => ‖w x - c • EuclideanSpace.single 2 1‖ ^ 2) (radiusSlab h (u + 1 / 2)))
    (hPBound : (∫ x in radiusSlab h (u + 1 / 2), p x ^ 2) ≤
      P * ∫ x in radiusSlab h (u + 1 / 2), strainDensity (A x))
    (hVBound : (∫ x in radiusSlab h (u + 1 / 2), ‖w x - c • EuclideanSpace.single 2 1‖ ^ 2) ≤
      V * ∫ x in radiusSlab h (u + 1 / 2), strainDensity (A x)) :
    |∫ x in rampSlab h (Ioo u (u + 1)), ⟪stressColumn p A x, w x - c • EuclideanSpace.single 2 1⟫_ℝ| ≤
      (4 + P + V / 2) * ∫ x in rampSlab h (Ioo (u - 1) (u + 2)), strainDensity (A x) := by
  have hRadius := radiusSlab_subset_enlargedRamp hRadiusUpper
  have hLocal := abs_ramp_pairing_le_of_local_estimates hh measurableSet_Ioo
    (ramp_subset_radiusSlab hRadiusLower) hPair
    (hF.mono_set hRadius) hP hV hPBound hVBound
  have hEnlarge := setIntegral_mono_set hF (Eventually.of_forall fun x => strainDensity_nonneg (A x))
    (LE.le.eventuallyLE hRadius)
  exact hLocal.trans (mul_le_mul_of_nonneg_left hEnlarge (by linarith only [hP₀, hV₀]))

theorem tube_decay_of_enlarged_ramp_bounds
    {h : ℝ → ℝ} (hh : Measurable h) {a b C : ℝ} (hC : 0 < C)
    {w : Cartesian → Cartesian} {p : Cartesian → ℝ} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hDensity : IntegrableOn (fun x => strainDensity (A x)) (rampSlab h (Icc a b)))
    (hPair : IntegrableOn (fun x => ⟪stressColumn p A x, w x⟫_ℝ) (rampSlab h (Icc a b)))
    (hColumn : IntegrableOn (fun x => stressColumn p A x 2) (rampSlab h (Icc a b)))
    (hForce : ∀ᵐ z ∂(volume.restrict (Icc a b)),
      (∫ y in Metric.ball (0 : Transverse) (h z), stressColumn p A (sectionPoint y z) 2) = 0)
    (hSmooth : ∀ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ → tsupport χ ⊆ Ioo a b →
      2 * (∫ x in rampSlab h (Icc a b), χ (x 2) * strainDensity (A x)) +
      (∫ x in rampSlab h (Icc a b), deriv χ (x 2) * ⟪stressColumn p A x, w x⟫_ℝ) = 0)
    (hSlabs : ∀ r, 2 ≤ r → r + 2 ≤ (b - a) / 2 → ∃ cL cR : ℝ,
      |∫ x in rampSlab h (Ioo (a + r) (a + r + 1)),
          ⟪stressColumn p A x, w x - cL • EuclideanSpace.single 2 1⟫_ℝ| ≤
        C * (∫ x in rampSlab h (Ioo (a + r - 1) (a + r + 2)), strainDensity (A x)) ∧
      |∫ x in rampSlab h (Ioo (b - r - 1) (b - r)),
          ⟪stressColumn p A x, w x - cR • EuclideanSpace.single 2 1⟫_ℝ| ≤
        C * (∫ x in rampSlab h (Ioo (b - r - 2) (b - r + 1)), strainDensity (A x))) :
    ∀ d, 1 ≤ d → d ≤ (b - a) / 2 →
      energy h (fun x => strainDensity (A x)) a b d ≤
        rampDecayFactor C ^ ⌊(d - 1) / 3⌋ * energy h (fun x => strainDensity (A x)) a b 0 := by
  let f (x : Cartesian) := strainDensity (A x)
  let G (x : Cartesian) := ⟪stressColumn p A x, w x⟫_ℝ
  let E := energy h f a b
  have hNonneg (x : Cartesian) : 0 ≤ f x := strainDensity_nonneg (A x)
  have hStep (r : ℝ) (hr : 2 ≤ r) (hGap : r + 2 ≤ (b - a) / 2) :
      2 * E (r + 2) ≤ C * (E (r - 1) - E (r + 2)) := by
    let u := a + r
    let v := b - r
    let L := Ioo u (u + 1)
    let R := Ioo (v - 1) v
    have hGap' : u + 2 ≤ v := by dsimp only [u, v]; linarith only [hGap]
    have hau : a < u := by dsimp only [u]; linarith only [hr]
    have hvb : v < b := by dsimp only [v]; linarith only [hr]
    have hL : L ⊆ Icc a b := fun _ hz =>
      ⟨hau.le.trans hz.1.le, by linarith only [hz.2, hGap', hvb]⟩
    have hR : R ⊆ Icc a b := fun _ hz =>
      ⟨by linarith only [hz.1, hGap', hau], hz.2.le.trans hvb.le⟩
    have hWeak := weak_identity_for_linear_ramp hau hvb hGap'
      (fun z => ae_restrict_of_ae (ae_axial_ne z)) hDensity hPair hSmooth
    rw [integral_cutoffSlope_eq_ramps hh hau.le hvb.le hGap' hPair] at hWeak
    obtain ⟨cL, cR, hSlabL, hSlabR⟩ := hSlabs r hr hGap
    have hTranslation (J : Set ℝ) (hJ : MeasurableSet J) (hJB : J ⊆ Icc a b) (c : ℝ) :
        (∫ x in rampSlab h J, ⟪stressColumn p A x, w x - c • EuclideanSpace.single 2 1⟫_ℝ) =
          ∫ x in rampSlab h J, G x := by
      have hB := rampSlab_mono h hJB
      simpa only [one_mul] using setIntegral_sub_axialTranslation hh hJ (g := fun _ => 1)
        (by simpa only [one_mul] using hColumn.mono_set hB)
        (by simpa only [one_mul] using hPair.mono_set hB)
        (ae_restrict_of_ae_restrict_of_subset hJB hForce) c
    have hLeft := hTranslation L measurableSet_Ioo hL cL
    have hRight := hTranslation R measurableSet_Ioo hR cR
    change |∫ x in rampSlab h L, ⟪stressColumn p A x, w x - cL • EuclideanSpace.single 2 1⟫_ℝ| ≤ _ at hSlabL
    change |∫ x in rampSlab h R, ⟪stressColumn p A x, w x - cR • EuclideanSpace.single 2 1⟫_ℝ| ≤ _ at hSlabR
    rw [hLeft] at hSlabL
    rw [hRight] at hSlabR
    have hInner := inner_energy_le_cutoffIntegral hh (show 0 ≤ r by linarith only [hr]) hDensity hNonneg
    have hEnlarged := mul_le_mul_of_nonneg_left
      (enlarged_ramps_energy_le_shell hh (show 1 ≤ r by linarith only [hr]) hGap hDensity hNonneg) hC.le
    have hLBound := neg_abs_le (∫ x in rampSlab h L, G x)
    have hRBound := le_abs_self (∫ x in rampSlab h R, G x)
    change 2 * (∫ x in rampSlab h (Icc a b), cutoff u v (x 2) * f x) +
      ((∫ x in rampSlab h L, G x) - (∫ x in rampSlab h R, G x)) = 0 at hWeak
    change E (r + 2) ≤ ∫ x in rampSlab h (Icc a b), cutoff u v (x 2) * f x at hInner
    change _ ≤ C * (E (r - 1) - E (r + 2)) at hEnlarged
    rw [mul_add] at hEnlarged
    linarith only [hWeak, hInner, hSlabL, hSlabR, hEnlarged, hLBound, hRBound]
  let E₀ (r : ℝ) := E (max 0 r)
  have hMono : Antitone E₀ := by
    intro c d hcd
    exact energy_antitoneOn hDensity hNonneg (mem_Ici.mpr (le_max_left _ _))
      (mem_Ici.mpr (le_max_left _ _))
      (max_le_max_left 0 hcd)
  have hDecay := strainEnergy_le_floor_of_ramp_factor hC hMono
    (fun r hr hr₂ => by
      simpa only [E₀, max_eq_right (show 0 ≤ r + 2 by linarith only [hr]),
        max_eq_right (show 0 ≤ r - 1 by linarith only [hr])] using hStep r hr hr₂)
  intro d hd hd₂
  simpa only [E₀, max_eq_right (show 0 ≤ d by linarith only [hd]), max_self] using hDecay d hd hd₂

/-- On expanding slabs, the fixed finite total energy makes the decay bound
vanish on every fixed central slab. -/
theorem central_energy_eq_zero_of_uniform_slab_decay {h : ℝ → ℝ} {f : Cartesian → ℝ}
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hf : IntegrableOn f (rampSlab h univ)) (hf₀ : ∀ x, 0 ≤ f x)
    (hDecay : ∀ R > 0, ∀ d, 1 ≤ d → d ≤ R →
      energy h f (-R) R d ≤ θ ^ ⌊(d - 1) / 3⌋ * energy h f (-R) R 0)
    {M : ℝ} (hM : 0 ≤ M) : energy h f (-M) M 0 = 0 := by
  let total := ∫ x in rampSlab h univ, f x
  have hBound (n : ℕ) : energy h f (-M) M 0 ≤ θ ^ n * total := by
    let d := 1 + 3 * (n : ℝ)
    let R := M + d
    have hd : 1 ≤ d := le_add_of_nonneg_right (by positivity)
    have hdR : d ≤ R := le_add_of_nonneg_left hM
    have hR : 0 < R := (zero_lt_one.trans_le hd).trans_le hdR
    have hEq : energy h f (-R) R d = energy h f (-M) M 0 := by
      unfold energy
      rw [add_zero, sub_zero, show -R + d = -M by dsimp only [R]; ring,
        show R - d = M by dsimp only [R]; ring]
    have hOuter : energy h f (-R) R 0 ≤ total := setIntegral_mono_set hf
      (Eventually.of_forall hf₀) (LE.le.eventuallyLE (rampSlab_mono h (subset_univ _)))
    have h := hDecay R hR d hd hdR
    rw [hEq, show (d - 1) / 3 = (n : ℝ) by dsimp only [d]; ring,
      Int.floor_natCast, zpow_natCast] at h
    exact h.trans (mul_le_mul_of_nonneg_left hOuter (pow_nonneg hθ.le _))
  have hLim : Tendsto (fun n : ℕ => θ ^ n * total) atTop (𝓝 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ.le hθ₁).mul_const total
  exact le_antisymm (ge_of_tendsto hLim (Eventually.of_forall hBound)) (integral_nonneg hf₀)

/-- Vanishing central energy on every bounded slab gives vanishing energy density
almost everywhere on the tube. -/
theorem ae_zero_of_uniform_slab_decay {h : ℝ → ℝ} {f : Cartesian → ℝ}
    {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ < 1)
    (hf : IntegrableOn f (rampSlab h univ)) (hf₀ : ∀ x, 0 ≤ f x)
    (hDecay : ∀ R > 0, ∀ d, 1 ≤ d → d ≤ R →
      energy h f (-R) R d ≤ θ ^ ⌊(d - 1) / 3⌋ * energy h f (-R) R 0) :
    ∀ᵐ x ∂volume.restrict (rampSlab h univ), f x = 0 := by
  let S (n : ℕ) := rampSlab h (Icc (-(n : ℝ)) n)
  have hCover : (⋃ n, S n) = rampSlab h univ := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp hx
      exact ⟨mem_univ _, hn.2⟩
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_gt |x 2|
      exact mem_iUnion.mpr ⟨n, ⟨abs_le.mp hn.le, hx.2⟩⟩
  rw [← hCover]
  apply (ae_restrict_iUnion_iff S _).mpr
  intro n
  have hInt : IntegrableOn f (S n) := hf.mono_set (rampSlab_mono h (subset_univ _))
  have hZero : (∫ x in S n, f x) = 0 := by
    have h := central_energy_eq_zero_of_uniform_slab_decay hθ hθ₁ hf hf₀ hDecay
      (Nat.cast_nonneg (α := ℝ) n)
    simpa only [energy, add_zero, sub_zero, S] using h
  exact (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hf₀) hInt).mp hZero

theorem strain_eq_zero_of_strainDensity_eq_zero {A : Cartesian →L[ℝ] Cartesian}
    (h : strainDensity A = 0) : strain A = 0 := by
  have hColumn (j : Fin 3) : strain A (EuclideanSpace.single j 1) = 0 := by
    have hSq : ‖strain A (EuclideanSpace.single j 1)‖ ^ 2 ≤ strainDensity A :=
      Finset.single_le_sum (f := fun i : Fin 3 => ‖strain A (EuclideanSpace.single i 1)‖ ^ 2)
        (fun i _ => sq_nonneg ‖strain A (EuclideanSpace.single i 1)‖) (Finset.mem_univ j)
    rw [h] at hSq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hSq (sq_nonneg _)))
  ext x
  have hBasis : (∑ j, x j • (EuclideanSpace.single j 1 : Cartesian)) = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  rw [← hBasis, map_sum]
  simp [hColumn]

end DropFormation.Manuscript.AppC.Lemma02DecayFromSlabs
