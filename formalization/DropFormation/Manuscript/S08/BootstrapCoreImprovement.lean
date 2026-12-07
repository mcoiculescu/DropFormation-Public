import DropFormation.Manuscript.S08.BootstrapCoreConfinement
import DropFormation.Manuscript.S08.BootstrapCoreDamping
import DropFormation.Manuscript.S08.BootstrapCoreMaterial
import DropFormation.Manuscript.S08.BootstrapCoreSources

/-!
The central-neck X₃ and X₄ improvement in Proposition 8.1. The height and
forcing are expressed at fixed volume labels, and the height and modulation
laws determine the motion in the curvature scale.
-/

namespace DropFormation.Manuscript.S08.BootstrapCoreImprovement

open Set
open AppF (JointSpatialJets)
open BootstrapCoreConfinement BootstrapCoreDamping BootstrapCoreMaterial
open BootstrapCoreSources BootstrapCoreTaylor Similarity S03.Prop01

/-- The dilation rate of the curvature coordinate. -/
noncomputable def coreRate (p M₁ : ℝ → ℝ) (t : ℝ) : ℝ := responseRate deltaZero + p t + M₁ t

/-- The forcing evaluated at the moving minimum in volume labels. -/
def centerForcing (center : ℝ → ℝ) (g : ℝ → ℝ → ℝ) (t : ℝ) : ℝ := g t (center t)

/-- The fixed-label normalized height, closure forcing, and curvature scale
on the bootstrap interval. -/
structure Evolution (T : ℝ) (center length q p M₀ M₁ : ℝ → ℝ) (Y g : ℝ → ℝ → ℝ) : Prop where
  heightJoints : JointSpatialJets 4 (fun (t : Icc (0 : ℝ) T) => Y t)
  forcingJoints : JointSpatialJets 4 (fun (t : Icc (0 : ℝ) T) => g t)
  minimum : ∀ t ∈ Icc (0 : ℝ) T, ∀ s, 1 ≤ Y t s
  length_pos : ∀ t ∈ Icc (0 : ℝ) T, 0 < length t
  tension_error_continuous : ContinuousOn p (Icc 0 T)
  curvature_modulation_continuous : ContinuousOn M₁ (Icc 0 T)
  center_derivative : ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt center (-(length t * M₀ t)) (Icc 0 T) t
  length_derivative : ∀ t ∈ Icc (0 : ℝ) T,
    HasDerivWithinAt length (-(coreRate p M₁ t) * length t) (Icc 0 T) t
  height_derivative : ∀ t ∈ Icc (0 : ℝ) T, ∀ s,
    HasDerivWithinAt (fun v => Y v s)
      (u (q t) (Y t s) - centerForcing center g t * Y t s + g t s) (Icc 0 T) t

/-- The scalar and forcing bounds used after choosing the core radius,
together with the relaxed and initial height-jet bounds. -/
structure Bounds (T r A : ℝ) (center length q p M₀ M₁ : ℝ → ℝ) (Y g : ℝ → ℝ → ℝ) : Prop where
  tension : ∀ t ∈ Icc (0 : ℝ) T, q t = qOfDelta deltaZero + p t + centerForcing center g t
  tension_range : ∀ t ∈ Icc (0 : ℝ) T, q t ∈ Icc (1 : ℝ) 2
  tension_error_small : ∀ t ∈ Icc (0 : ℝ) T, |p t| ≤ 3 / 2000
  center_damping : ∀ t ∈ Icc (0 : ℝ) T, |centerForcing center g t| + 4 * |M₁ t| ≤ 1 / 4
  modulation_small : ∀ t ∈ Icc (0 : ℝ) T, |M₀ t| + |M₁ t| ≤ r / 4
  center_slope : ∀ t ∈ Icc (0 : ℝ) T, iteratedDeriv 1 (coreProfile center length Y t) 0 = 0
  center_curvature : ∀ t ∈ Icc (0 : ℝ) T,
    iteratedDeriv 2 (coreProfile center length Y t) 0 = selectedCurvature
  relaxed_third : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |x| ≤ r →
    |iteratedDeriv 3 (coreProfile center length Y t) x| ≤ 2 * A
  forcing_third : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |x| ≤ r →
    |iteratedDeriv 3 (coreProfile center length g t) x| ≤ A / 4
  forcing_fourth : ∀ t ∈ Icc (0 : ℝ) T, ∀ x, |x| ≤ r →
    |iteratedDeriv 4 (coreProfile center length g t) x| ≤ A / 4
  initial_third : ∀ x, |x| ≤ r → |iteratedDeriv 3 (coreProfile center length Y 0) x| ≤ A
  initial_fourth : ∀ x, |x| ≤ r → |iteratedDeriv 4 (coreProfile center length Y 0) x| ≤ A

private theorem continuousOn_height_at_label {T : ℝ} {Y : ℝ → ℝ → ℝ}
    (hY : JointSpatialJets 4 (fun (t : Icc (0 : ℝ) T) => Y t)) (s : ℝ) :
    ContinuousOn (fun t => Y t s) (Icc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr
    (hY.continuous.comp (continuous_id.prodMk continuous_const))

set_option maxHeartbeats 1000000 in
/-- A radius fixed from the reference profile gives the undoubled third and
fourth jet bounds at the terminal point of each core characteristic. -/
theorem exists_radius_for_core_improvement {N : ℝ} (hN : 0 ≤ N) :
    ∃ ρ ∈ Ioc (0 : ℝ) 1, ∀ {T r : ℝ}, 0 ≤ T → 0 < r → r ≤ ρ →
      ∀ {center length q p M₀ M₁ : ℝ → ℝ} {Y g : ℝ → ℝ → ℝ},
        Evolution T center length q p M₀ M₁ Y g →
        Bounds T r (target selectedCurvature N) center length q p M₀ M₁ Y g →
        ∀ x, |x| ≤ r →
          |iteratedDeriv 3 (coreProfile center length Y T) x| ≤ target selectedCurvature N ∧
          |iteratedDeriv 4 (coreProfile center length Y T) x| ≤ target selectedCurvature N := by
  obtain ⟨ρ, hρ, hSource⟩ := exists_core_radius selectedCurvature hN
  refine ⟨ρ, hρ, ?_⟩
  intro T r hT hr hrρ center length q p M₀ M₁ Y g H B x hx
  let A := target selectedCurvature N
  let s := center T + length T * x
  let z := coordinate center length s
  let a := coreRate p M₁
  let e₀ := centerForcing center g
  let J (j : ℕ) := materialJet j center length Y s
  let K (j : ℕ) := materialJet j center length g s
  let F₃ (t : ℝ) := sourceThree (q t) (Y t s) (J 1 t) (J 2 t) + K 3 t
  let F₄ (t : ℝ) := sourceFour (q t) (Y t s) (J 1 t) (J 2 t) (J 3 t) + K 4 t
  let d (j t : ℝ) := -(u1 (q t) (Y t s) - e₀ t - j * a t)
  have hEnd : T ∈ Icc (0 : ℝ) T := ⟨hT, le_rfl⟩
  have hStart : (0 : ℝ) ∈ Icc (0 : ℝ) T := ⟨le_rfl, hT⟩
  have hℓ₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : length t ≠ 0 := (H.length_pos t ht).ne'
  have hTerminal : z T = x := by
    dsimp only [z, coordinate, s]
    calc
      (center T + length T * x - center T) / length T = length T * x / length T := by
        congr 1
        ring
      _ = x := by rw [mul_comm, mul_div_cancel_right₀ _ (hℓ₀ T hEnd)]
  have hzD (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      HasDerivWithinAt z (a t * z t + M₀ t) (Icc 0 T) t :=
    hasDerivWithinAt_coordinate (hℓ₀ t ht) (H.center_derivative t ht) (H.length_derivative t ht)
  have hzEnd : |z T| ≤ r := hTerminal.symm ▸ hx
  have hzCore : ∀ t ∈ Icc (0 : ℝ) T, |z t| ≤ r :=
    abs_le_of_affine_characteristic (fun t ht => (hzD t ht).continuousWithinAt) hzD
      (fun t ht => drift_lt_rate_mul_radius hr (hrρ.trans hρ.2)
        (B.tension_error_small t ht) (B.modulation_small t ht)) hzEnd
  have hCenterC : ContinuousOn center (Icc 0 T) :=
    fun t ht => (H.center_derivative t ht).continuousWithinAt
  have hLengthC : ContinuousOn length (Icc 0 T) :=
    fun t ht => (H.length_derivative t ht).continuousWithinAt
  have he₀C : ContinuousOn e₀ (Icc 0 T) := by
    have hc := continuousOn_iff_continuous_domRestrict.mp hCenterC
    exact continuousOn_iff_continuous_domRestrict.mpr
      (H.forcingJoints.continuous.comp (continuous_id.prodMk hc))
  have hqC : ContinuousOn q (Icc 0 T) :=
    ((continuousOn_const.add H.tension_error_continuous).add he₀C).congr
      (fun t ht => B.tension t ht)
  have haC : ContinuousOn a (Icc 0 T) :=
    (continuousOn_const.add H.tension_error_continuous).add H.curvature_modulation_continuous
  have hJC {j : ℕ} (hj : j ≤ 4) : ContinuousOn (J j) (Icc 0 T) :=
    continuousOn_materialJet hj s H.heightJoints hLengthC hℓ₀
  have hKC {j : ℕ} (hj : j ≤ 4) : ContinuousOn (K j) (Icc 0 T) :=
    continuousOn_materialJet hj s H.forcingJoints hLengthC hℓ₀
  have hHeightC := continuousOn_height_at_label H.heightJoints s
  have hHeight₀ (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : Y t s ≠ 0 :=
    (zero_lt_one.trans_le (H.minimum t ht s)).ne'
  have hU₁ : ContinuousOn (fun t => u1 (q t) (Y t s)) (Icc 0 T) :=
    (hqC.sub continuousOn_const).add (hqC.div (hHeightC.pow 2) fun t ht => pow_ne_zero _ (hHeight₀ t ht))
  have hU₂ : ContinuousOn (fun t => u2 (q t) (Y t s)) (Icc 0 T) :=
    (continuousOn_const.mul hqC).div (hHeightC.pow 3) fun t ht => pow_ne_zero _ (hHeight₀ t ht)
  have hU₃ : ContinuousOn (fun t => u3 (q t) (Y t s)) (Icc 0 T) :=
    (continuousOn_const.mul hqC).div (hHeightC.pow 4) fun t ht => pow_ne_zero _ (hHeight₀ t ht)
  have hU₄ : ContinuousOn (fun t => u4 (q t) (Y t s)) (Icc 0 T) :=
    (continuousOn_const.mul hqC).div (hHeightC.pow 5) fun t ht => pow_ne_zero _ (hHeight₀ t ht)
  have hJ₁ := hJC (j := 1) (by norm_num)
  have hJ₂ := hJC (j := 2) (by norm_num)
  have hJ₃ := hJC (j := 3) (by norm_num)
  have hJ₄ := hJC (j := 4) (by norm_num)
  have hF₃C : ContinuousOn F₃ (Icc 0 T) :=
    ((hU₃.mul (hJ₁.pow 3)).add (((continuousOn_const.mul hU₂).mul hJ₁).mul hJ₂)).add
      (hKC (j := 3) (by norm_num))
  have hF₄C : ContinuousOn F₄ (Icc 0 T) :=
    ((((hU₄.mul (hJ₁.pow 4)).add (((continuousOn_const.mul hU₃).mul (hJ₁.pow 2)).mul hJ₂)).add
      ((continuousOn_const.mul hU₂).mul (hJ₂.pow 2))).add
      (((continuousOn_const.mul hU₂).mul hJ₁).mul hJ₃)).add (hKC (j := 4) (by norm_num))
  have hdC (j : ℝ) : ContinuousOn (d j) (Icc 0 T) :=
    ((hU₁.sub he₀C).sub (continuousOn_const.mul haC)).neg
  have hdBound (j : ℝ) (hj : 3 ≤ j) (hj₄ : j ≤ 4) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) :
      (1 / 2 : ℝ) ≤ d j t := by
    apply le_neg.mpr
    exact coefficient_le_neg_half (H.minimum t ht s) (zero_le_one.trans (B.tension_range t ht).1)
      (B.tension t ht) (B.tension_error_small t ht) hj hj₄ (B.center_damping t ht)
  have hForcing (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : |F₃ t| ≤ A / 2 ∧ |F₄ t| ≤ A / 2 := by
    have hP : coreProfile center length Y t (z t) = Y t s := coreProfile_coordinate (hℓ₀ t ht)
    have hPX : 1 ≤ coreProfile center length Y t (z t) := hP.symm ▸ H.minimum t ht s
    have hPoly := hSource hr.le hrρ (contDiff_coreProfile (H.heightJoints.slices ⟨t, ht⟩))
      (B.center_slope t ht) (B.center_curvature t ht) (B.relaxed_third t ht)
      (B.tension_range t ht).1 (B.tension_range t ht).2 (hzCore t ht) hPX
    rw [hP] at hPoly
    have hK₃ : |K 3 t| ≤ A / 4 := B.forcing_third t ht (z t) (hzCore t ht)
    have hK₄ : |K 4 t| ≤ A / 4 := B.forcing_fourth t ht (z t) (hzCore t ht)
    have hP₃ : |sourceThree (q t) (Y t s) (J 1 t) (J 2 t)| ≤ A / 4 := hPoly.1
    have hP₄ : |sourceFour (q t) (Y t s) (J 1 t) (J 2 t) (J 3 t)| ≤ A / 4 := hPoly.2
    exact ⟨(abs_add_le _ _).trans (by linarith only [hP₃, hK₃]),
      (abs_add_le _ _).trans (by linarith only [hP₄, hK₄])⟩
  have hD (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) T) :
      HasDerivAt (J 3) (-d 3 t * J 3 t + F₃ t) t ∧
      HasDerivAt (J 4) (-d 4 t * J 4 t + F₄ t) t := by
    have ht' : t ∈ Icc (0 : ℝ) T := Ioo_subset_Icc_self ht
    have h := hasDerivWithinAt_materialJet_three_and_four ordConnected_Icc (center := center)
      H.heightJoints H.forcingJoints
      (fun t ht s => zero_lt_one.trans_le (H.minimum t ht s)) hℓ₀ hqC he₀C H.height_derivative
      ht' s (H.length_derivative t ht')
    refine ⟨(h.1.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_,
      (h.2.hasDerivAt (Icc_mem_nhds ht.1 ht.2)).congr_deriv ?_⟩
    · dsimp only [d, F₃, a, J, K, e₀]
      ring
    · dsimp only [d, F₄, a, J, K, e₀]
      ring
  have h₃ : |J 3 T| ≤ A := abs_le_of_damped_source hT hJ₃ (hdC 3) hF₃C
    (fun t ht => (hD t ht).1) (hdBound 3 le_rfl (by norm_num))
    (fun t ht => (hForcing t ht).1) (B.initial_third (z 0) (hzCore 0 hStart))
  have h₄ : |J 4 T| ≤ A := abs_le_of_damped_source hT hJ₄ (hdC 4) hF₄C
    (fun t ht => (hD t ht).2) (hdBound 4 (by norm_num) le_rfl)
    (fun t ht => (hForcing t ht).2) (B.initial_fourth (z 0) (hzCore 0 hStart))
  have hTerm : coordinate center length s T = x := hTerminal
  exact ⟨by simpa only [J, materialJet, hTerm] using h₃,
    by simpa only [J, materialJet, hTerm] using h₄⟩

end DropFormation.Manuscript.S08.BootstrapCoreImprovement
