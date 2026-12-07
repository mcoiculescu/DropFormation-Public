import DropFormation.Manuscript.AppA.Lemma05AnnularKernel
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Annular frequency profiles in Lemma A.5

The normalized kernel estimate applies to a fixed pair of smooth annular
profiles multiplied by an affine normal-height factor and the radial
exponential. Frequency differentiation contributes only polynomial factors in
the normal height. The exponential absorbs those factors before rescaling.
-/

open MeasureTheory Set
open scoped BigOperators ContDiff FourierTransform LineDeriv

namespace DropFormation.Manuscript.AppA.Lemma05AnnularProfiles

noncomputable section

open Lemma05AnnularKernel

private theorem norm_iteratedFDerivWithin_radial_damping_le
    {Y M : ℝ} (hY : 0 ≤ Y) (hM : 1 ≤ M) {k : ℕ} {ξ : Plane}
    (hξ : ξ ≠ 0)
    (hrad : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ‖iteratedFDerivWithin ℝ i (norm : Plane → ℝ) ({0}ᶜ : Set Plane) ξ‖ ≤ M) :
    ‖iteratedFDerivWithin ℝ k (fun z : Plane => Real.exp (-Y * ‖z‖))
        ({0}ᶜ : Set Plane) ξ‖ ≤
      (k.factorial : ℝ) * Real.exp (-Y * ‖ξ‖) * (M * (1 + Y)) ^ k := by
  let U : Set Plane := {0}ᶜ
  let f : Plane → ℝ := (-Y) • (norm : Plane → ℝ)
  have hξU : ξ ∈ U := by simpa [U] using hξ
  have hU : UniqueDiffOn ℝ U := isOpen_compl_singleton.uniqueDiffOn
  have hρ : ContDiffOn ℝ ⊤ (norm : Plane → ℝ) U := by
    intro z hz
    have hz0 : z ≠ 0 := by simpa [U] using hz
    exact (contDiffAt_norm ℝ hz0).contDiffWithinAt
  have hf : ContDiffOn ℝ ⊤ f U := hρ.const_smul (-Y)
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  have hD : 1 ≤ M * (1 + Y) := by
    rw [mul_add, mul_one]
    linarith [mul_nonneg hM0 hY]
  have houter : ∀ i : ℕ, i ≤ k →
      ‖iteratedFDerivWithin ℝ i Real.exp Set.univ (f ξ)‖ ≤ Real.exp (-Y * ‖ξ‖) := by
    intro i _
    rw [iteratedFDerivWithin_univ, norm_iteratedFDeriv_eq_norm_iteratedDeriv,
      iteratedDeriv_eq_iterate, Real.iter_deriv_exp, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
    simp [f, smul_eq_mul]
  have hinner : ∀ i : ℕ, 1 ≤ i → i ≤ k →
      ‖iteratedFDerivWithin ℝ i f U ξ‖ ≤ (M * (1 + Y)) ^ i := by
    intro i hi hik
    have hiρ : ContDiffWithinAt ℝ i (norm : Plane → ℝ) U ξ :=
      (hρ ξ hξU).of_le le_top
    change ‖iteratedFDerivWithin ℝ i ((-Y) • (norm : Plane → ℝ)) U ξ‖ ≤ _
    rw [iteratedFDerivWithin_const_smul_apply hiρ hU hξU, norm_smul,
      Real.norm_eq_abs, abs_neg, abs_of_nonneg hY]
    calc
      Y * ‖iteratedFDerivWithin ℝ i (norm : Plane → ℝ) U ξ‖ ≤ Y * M :=
        mul_le_mul_of_nonneg_left (hrad i hi hik) hY
      _ ≤ M * (1 + Y) := by
        rw [mul_add, mul_one, mul_comm Y M]
        linarith
      _ ≤ (M * (1 + Y)) ^ i := by
        simpa only [pow_one] using pow_le_pow_right₀ hD hi
  have hchain := norm_iteratedFDerivWithin_comp_le (f := f) (g := Real.exp)
    (x := ξ) (n := k) (s := U) (t := Set.univ) (N := ⊤)
    Real.contDiff_exp.contDiffOn hf le_top uniqueDiffOn_univ hU (fun _ _ => Set.mem_univ _)
    hξU houter hinner
  simpa only [Function.comp_def, f, Pi.smul_apply, smul_eq_mul, U] using hchain


/-- Compactness bounds finitely many frequency derivatives uniformly. -/
private theorem exists_uniform_derivative_bound {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : Plane → F} {K U : Set Plane} (hK : IsCompact K)
    (hU : IsOpen U) (hKU : K ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (k : ℕ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ n : ℕ, n ≤ k → ∀ ξ ∈ K,
      ‖iteratedFDerivWithin ℝ n f U ξ‖ ≤ B := by
  classical
  have hbound (n : Fin (k + 1)) : ∃ C : ℝ, ∀ ξ ∈ K,
      ‖iteratedFDerivWithin ℝ n.val f U ξ‖ ≤ C := by
    have hcont := hf.continuousOn_iteratedFDerivWithin (m := n.val) (by simp) hU.uniqueDiffOn
    exact hK.exists_bound_of_continuousOn (hcont.mono hKU)
  choose C hC using hbound
  let S : ℝ := ∑ n : Fin (k + 1), max 0 (C n)
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => le_max_left _ _)
  refine ⟨1 + S, by linarith, ?_⟩
  intro n hn ξ hξ
  let i : Fin (k + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
  have hTerm : max 0 (C i) ≤ S :=
    Finset.single_le_sum (f := fun j => max 0 (C j)) (fun _ _ => le_max_left _ _)
      (Finset.mem_univ i)
  exact (hC i ξ hξ).trans ((le_max_right 0 (C i)).trans (hTerm.trans (by linarith)))

private theorem integral_norm_supported_le {m : Symbol} {K : Set Plane} {B : ℝ}
    (hK : IsCompact K) (hs : tsupport (m : Plane → ℂ) ⊆ K)
    (hB : ∀ ξ ∈ K, ‖m ξ‖ ≤ B) :
    (∫ ξ : Plane, ‖m ξ‖) ≤ B * volume.real K := by
  have hrestrict : (∫ ξ in K, ‖m ξ‖) = ∫ ξ : Plane, ‖m ξ‖ := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro ξ hξ
    have hz : m ξ = 0 := image_eq_zero_of_notMem_tsupport fun h => hξ (hs h)
    simp [hz]
  rw [← hrestrict]
  calc
    _ ≤ ∫ _ in K, B := setIntegral_mono_on m.integrable.norm.integrableOn
      (integrableOn_const hK.measure_ne_top) hK.measurableSet hB
    _ = B * volume.real K := by rw [setIntegral_const, smul_eq_mul, mul_comm]

/-- Operator norm bounds on a compact common support give both frequency masses. -/
theorem integral_norm_and_third_direction_le {m : Symbol} {K : Set Plane} {B : ℝ}
    (hK : IsCompact K) (hs : tsupport (m : Plane → ℂ) ⊆ K)
    (h₀ : ∀ ξ ∈ K, ‖m ξ‖ ≤ B)
    (h₃ : ∀ ξ ∈ K, ‖iteratedFDeriv ℝ 3 (m : Plane → ℂ) ξ‖ ≤ B) :
    (∫ ξ : Plane, ‖m ξ‖) ≤ B * volume.real K ∧
    ∀ v : Plane, ‖v‖ = 1 →
      (∫ ξ : Plane, ‖(∂^{fun _ : Fin 3 => v} m) ξ‖) ≤ B * volume.real K := by
  refine ⟨integral_norm_supported_le hK hs h₀, ?_⟩
  intro v hv
  refine integral_norm_supported_le hK
    ((SchwartzMap.tsupport_iteratedLineDerivOp_subset (fun _ : Fin 3 => v) m).trans hs) ?_
  intro ξ hξ
  rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
  apply le_trans _ (h₃ ξ hξ)
  simpa only [hv, Finset.prod_const_one, mul_one] using
    (iteratedFDeriv ℝ 3 (m : Plane → ℂ) ξ).le_opNorm (fun _ : Fin 3 => v)

/-- A polynomial factor in the scaled normal height can be absorbed by half the decay. -/
private theorem polynomial_exp_le {r Y : ℝ} (hr : 0 < r) (hY : 0 ≤ Y) (k : ℕ) :
    (1 + Y) ^ k * Real.exp (-r * Y) ≤
      ((k.factorial : ℝ) * Real.exp (r / 2) / (r / 2) ^ k) * Real.exp (-(r / 2) * Y) := by
  let a : ℝ := r / 2
  have ha : 0 < a := div_pos hr (by norm_num)
  have hSeries := (div_le_iff₀ (show 0 < (k.factorial : ℝ) by positivity)).mp
    (Real.pow_div_factorial_le_exp (a * (1 + Y)) (by positivity) k)
  have hPoly : (1 + Y) ^ k ≤
      ((k.factorial : ℝ) * Real.exp a / a ^ k) * Real.exp (a * Y) := by
    calc
      (1 + Y) ^ k = (a * (1 + Y)) ^ k / a ^ k := by
        rw [mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero _ ha.ne')]
      _ ≤ Real.exp (a * (1 + Y)) * (k.factorial : ℝ) / a ^ k :=
        div_le_div_of_nonneg_right hSeries (pow_nonneg ha.le _)
      _ = _ := by rw [mul_add, mul_one, Real.exp_add]; ring
  calc
    _ ≤ (((k.factorial : ℝ) * Real.exp a / a ^ k) * Real.exp (a * Y)) *
        Real.exp (-r * Y) := mul_le_mul_of_nonneg_right hPoly (Real.exp_pos _).le
    _ = _ := by
      rw [mul_assoc, ← Real.exp_add]
      congr 2
      dsimp [a]
      ring

/-- The two fixed compact frequency profiles occur in the affine normal-height factor. -/
def dampedProfile (P Q : Plane → ℂ) (Y : ℝ) (ξ : Plane) : ℂ :=
  Real.exp (-Y * ‖ξ‖) • (P ξ + Y • Q ξ)

theorem dampedProfile_support {P Q : Plane → ℂ} {K : Set Plane}
    (hK : IsClosed K) (hP : tsupport P ⊆ K) (hQ : tsupport Q ⊆ K) (Y : ℝ) :
    tsupport (dampedProfile P Q Y) ⊆ K := by
  apply closure_minimal _ hK
  intro ξ hξ
  by_contra hOutside
  have hP₀ : P ξ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hOutside (hP h))
  have hQ₀ : Q ξ = 0 := image_eq_zero_of_notMem_tsupport (fun h => hOutside (hQ h))
  exact hξ (by simp [dampedProfile, hP₀, hQ₀])

theorem dampedProfile_smooth {P Q : Plane → ℂ} {K : Set Plane}
    (hK : IsClosed K) (hK₀ : (0 : Plane) ∉ K) (hP : tsupport P ⊆ K) (hQ : tsupport Q ⊆ K)
    (hPs : ContDiff ℝ ∞ P) (hQs : ContDiff ℝ ∞ Q) (Y : ℝ) :
    ContDiff ℝ ∞ (dampedProfile P Q Y) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ ∈ K
  · have hx : ξ ≠ 0 := fun hx => hK₀ (hx ▸ hξ)
    have hρ := contDiffAt_norm ℝ (n := (∞ : ℕ∞ω)) hx
    exact (Real.contDiff_exp.contDiffAt.comp ξ (hρ.const_smul (-Y))).smul
      (hPs.contDiffAt.add (hQs.contDiffAt.const_smul Y))
  · apply ContDiffAt.congr_of_eventuallyEq contDiffAt_const
    filter_upwards [hK.isOpen_compl.mem_nhds hξ] with z hz
    exact image_eq_zero_of_notMem_tsupport (fun h =>
      hz (dampedProfile_support hK hP hQ Y h))

/-- The normalized damped profiles are actual Schwartz multipliers. -/
def dampedSchwartz {P Q : Plane → ℂ} {K : Set Plane} (hK : IsCompact K)
    (hK₀ : (0 : Plane) ∉ K) (hP : tsupport P ⊆ K) (hQ : tsupport Q ⊆ K)
    (hPs : ContDiff ℝ ∞ P) (hQs : ContDiff ℝ ∞ Q) (Y : ℝ) : Symbol :=
  HasCompactSupport.toSchwartzMap (f := dampedProfile P Q Y)
    (hK.of_isClosed_subset (isClosed_tsupport _) (dampedProfile_support hK.isClosed hP hQ Y))
    (dampedProfile_smooth hK.isClosed hK₀ hP hQ hPs hQs Y)

theorem exists_damped_derivative_bound {P Q : Plane → ℂ} {K : Set Plane}
    (hK : IsCompact K) (hP : tsupport P ⊆ K) (hQ : tsupport Q ⊆ K)
    (hPs : ContDiff ℝ ∞ P) (hQs : ContDiff ℝ ∞ Q)
    {r : ℝ} (hr : 0 < r) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ Y : ℝ, 0 ≤ Y → ∀ ξ : Plane,
      ‖iteratedFDeriv ℝ k (dampedProfile P Q Y) ξ‖ ≤ C * Real.exp (-(r / 2) * Y) := by
  let U : Set Plane := {0}ᶜ
  have hU : IsOpen U := isOpen_compl_singleton
  have hKU : K ⊆ U := by
    intro ξ hξ
    have hξ₀ : ξ ≠ 0 := by
      intro hZero
      have h := hMin ξ hξ
      rw [hZero, norm_zero] at h
      exact (not_le_of_gt hr) h
    simpa [U] using hξ₀
  have hρ : ContDiffOn ℝ ∞ (norm : Plane → ℝ) U := by
    intro ξ hξ
    have hξ₀ : ξ ≠ 0 := by simpa [U] using hξ
    exact (contDiffAt_norm ℝ hξ₀).contDiffWithinAt
  obtain ⟨M, hM, hRadius⟩ :=
    exists_uniform_derivative_bound hK hU hKU hρ k
  obtain ⟨B₁, hB₁, hBoundP⟩ :=
    exists_uniform_derivative_bound hK hU hKU hPs.contDiffOn k
  obtain ⟨B₂, hB₂, hBoundQ⟩ :=
    exists_uniform_derivative_bound hK hU hKU hQs.contDiffOn k
  let B := B₁ + B₂
  let T : ℝ := ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) * (i.factorial : ℝ) * M ^ i * B
  let D : ℝ := ((k + 1).factorial : ℝ) * Real.exp (r / 2) / (r / 2) ^ (k + 1)
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hB₀ : 0 ≤ B := by dsimp [B]; linarith
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨T * D, mul_nonneg hT hD, ?_⟩
  intro Y hY ξ
  by_cases hξ : ξ ∈ K
  · have hξU := hKU hξ
    have hξ₀ : ξ ≠ 0 := by simpa [U] using hξU
    have hExp : Real.exp (-Y * ‖ξ‖) ≤ Real.exp (-r * Y) :=
      Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hY (sub_nonneg.mpr (hMin ξ hξ))])
    have hDamp : ContDiffOn ℝ ∞ (fun z : Plane => Real.exp (-Y * ‖z‖)) U := by
      intro z hz
      exact Real.contDiff_exp.contDiffAt.comp_contDiffWithinAt z ((hρ z hz).const_smul (-Y))
    have hAffine : ContDiffOn ℝ ∞ (fun z : Plane => P z + Y • Q z) U :=
      hPs.contDiffOn.add (hQs.contDiffOn.const_smul Y)
    rw [← iteratedFDerivWithin_of_isOpen (f := dampedProfile P Q Y) k hU hξU]
    calc
      _ ≤ ∑ i ∈ Finset.range (k + 1), (k.choose i : ℝ) *
          ‖iteratedFDerivWithin ℝ i (fun z : Plane => Real.exp (-Y * ‖z‖)) U ξ‖ *
          ‖iteratedFDerivWithin ℝ (k - i) (fun z : Plane => P z + Y • Q z) U ξ‖ :=
        norm_iteratedFDerivWithin_smul_le hDamp hAffine hU.uniqueDiffOn hξU (by simp)
      _ ≤ ∑ i ∈ Finset.range (k + 1),
          ((k.choose i : ℝ) * (i.factorial : ℝ) * M ^ i * B) *
            ((1 + Y) ^ (k + 1) * Real.exp (-r * Y)) := by
        apply Finset.sum_le_sum
        intro i hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        have hAff : ‖iteratedFDerivWithin ℝ (k - i) (fun z : Plane => P z + Y • Q z) U ξ‖
            ≤ B * (1 + Y) := by
          have hPxi : ContDiffWithinAt ℝ (k - i : ℕ) P U ξ :=
            hPs.contDiffWithinAt.of_le (by simp)
          have hQxi : ContDiffWithinAt ℝ (k - i : ℕ) Q U ξ :=
            hQs.contDiffWithinAt.of_le (by simp)
          have hScaledQ : ContDiffWithinAt ℝ (k - i : ℕ) (Y • Q) U ξ := hQxi.const_smul Y
          change ‖iteratedFDerivWithin ℝ (k - i) (P + Y • Q) U ξ‖ ≤ _
          rw [iteratedFDerivWithin_add_apply hPxi hScaledQ hU.uniqueDiffOn hξU,
            iteratedFDerivWithin_const_smul_apply hQxi hU.uniqueDiffOn hξU]
          calc
            _ ≤ ‖iteratedFDerivWithin ℝ (k - i) P U ξ‖ +
                ‖Y • iteratedFDerivWithin ℝ (k - i) Q U ξ‖ := norm_add_le _ _
            _ ≤ B₁ + Y * B₂ := by
              rw [norm_smul, Real.norm_of_nonneg hY]
              exact add_le_add (hBoundP (k - i) (Nat.sub_le _ _) ξ hξ)
                (mul_le_mul_of_nonneg_left (hBoundQ (k - i) (Nat.sub_le _ _) ξ hξ) hY)
            _ ≤ _ := by
              dsimp [B]
              nlinarith [mul_nonneg hY (zero_le_one.trans hB₁),
                zero_le_one.trans hB₁, zero_le_one.trans hB₂]
        have hRadiusExp :=
          norm_iteratedFDerivWithin_radial_damping_le hY hM (k := i) hξ₀
            (fun j _ hj => hRadius j (hj.trans hik) ξ hξ)
        have hPow : (1 + Y) ^ i ≤ (1 + Y) ^ k :=
          pow_le_pow_right₀ (by linarith) hik
        have hBoundDamp :
            ‖iteratedFDerivWithin ℝ i (fun z : Plane => Real.exp (-Y * ‖z‖)) U ξ‖ ≤
              (i.factorial : ℝ) * Real.exp (-r * Y) * (M ^ i * (1 + Y) ^ k) := by
          refine hRadiusExp.trans ?_
          rw [mul_pow]
          exact mul_le_mul
            (mul_le_mul_of_nonneg_left hExp (by positivity))
            (mul_le_mul_of_nonneg_left hPow (by positivity)) (by positivity) (by positivity)
        refine (mul_le_mul
          (mul_le_mul_of_nonneg_left hBoundDamp (by positivity)) hAff
          (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [pow_succ]
        ring
      _ = T * ((1 + Y) ^ (k + 1) * Real.exp (-r * Y)) := by simp only [T, Finset.sum_mul]
      _ ≤ T * (D * Real.exp (-(r / 2) * Y)) :=
        mul_le_mul_of_nonneg_left (polynomial_exp_le hr hY (k + 1)) hT
      _ = _ := by ring
  · have hz : iteratedFDeriv ℝ k (dampedProfile P Q Y) ξ = 0 :=
      image_eq_zero_of_notMem_tsupport fun h =>
        hξ (dampedProfile_support hK.isClosed hP hQ Y (tsupport_iteratedFDeriv_subset k h))
    rw [hz, norm_zero]
    positivity

/-- Frequency differentiation and the two-dimensional integration by parts give uniform
normalized kernel mass. The width of the annulus is encoded by the support set. -/
theorem integral_norm_normalized_le {P Q : Plane → ℂ} {K : Set Plane}
    (hK : IsCompact K) (hP : tsupport P ⊆ K) (hQ : tsupport Q ⊆ K)
    (hPs : ContDiff ℝ ∞ P) (hQs : ContDiff ℝ ∞ Q)
    {r : ℝ} (hr : 0 < r) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y a : ℝ), 0 ≤ Y → 0 < a → ∀ degree : ℤ,
      (∫ x : Plane, ‖(𝓕⁻ (fun ξ : Plane =>
        a ^ degree • dampedProfile P Q Y (a⁻¹ • ξ))) x‖) ≤
        C * a ^ degree * Real.exp (-(r / 2) * Y) := by
  have hK₀ : (0 : Plane) ∉ K := fun h => (not_le_of_gt hr) (by simpa using hMin 0 h)
  obtain ⟨C₀, hC₀, hOrder₀⟩ := exists_damped_derivative_bound hK hP hQ hPs hQs hr hMin 0
  obtain ⟨C₃, hC₃, hOrder₃⟩ := exists_damped_derivative_bound hK hP hQ hPs hQs hr hMin 3
  let mass := (volume : Measure Plane).real K
  let C := 8 * ((C₀ + C₃) * mass) * spatialWeightIntegral
  have hMass : 0 ≤ mass := ENNReal.toReal_nonneg
  have hWeight : 0 ≤ spatialWeightIntegral := integral_nonneg fun _ => by positivity
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Y a hY ha degree
  let E := Real.exp (-(r / 2) * Y)
  let B := (C₀ + C₃) * E
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let m := dampedSchwartz hK hK₀ hP hQ hPs hQs Y
  have hCoe : (m : Plane → ℂ) = dampedProfile P Q Y := rfl
  have hs : tsupport (m : Plane → ℂ) ⊆ K := by
    rw [hCoe]
    exact dampedProfile_support hK.isClosed hP hQ Y
  have h₀ : ∀ ξ ∈ K, ‖m ξ‖ ≤ B := by
    intro ξ _
    change ‖dampedProfile P Q Y ξ‖ ≤ B
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact (hOrder₀ Y hY ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC₃) hE)
  have h₃ : ∀ ξ ∈ K, ‖iteratedFDeriv ℝ 3 (m : Plane → ℂ) ξ‖ ≤ B := by
    intro ξ _
    rw [hCoe]
    exact (hOrder₃ Y hY ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hE)
  obtain ⟨hMass₀, hMass₃⟩ := integral_norm_and_third_direction_le hK hs h₀ h₃
  calc
    _ ≤ a ^ degree * (8 * (B * mass) * spatialWeightIntegral) :=
      integral_norm_scaled_inverse_le (mul_nonneg hB hMass) ha degree hMass₀ hMass₃
    _ = _ := by dsimp [C, B, E]; ring

/-- With degrees l - 1 and l this gives the exact dyadic velocity and pressure
powers, respectively, in the annular estimate of Lemma A.5. -/
theorem integral_norm_dyadic_le {P Q : Plane → ℂ} {K : Set Plane}
    (hK : IsCompact K) (hP : tsupport P ⊆ K) (hQ : tsupport Q ⊆ K)
    (hPs : ContDiff ℝ ∞ P) (hQs : ContDiff ℝ ∞ Q)
    {r : ℝ} (hr : 0 < r) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℤ) (y : ℝ), 0 ≤ y → ∀ degree : ℤ,
      (∫ x : Plane, ‖(𝓕⁻ (fun ξ : Plane =>
        (2 : ℝ) ^ (degree * n) • dampedProfile P Q ((2 : ℝ) ^ n * y)
          (((2 : ℝ) ^ n)⁻¹ • ξ))) x‖) ≤
        C * (2 : ℝ) ^ (degree * n) * Real.exp (-(r / 2) * ((2 : ℝ) ^ n * y)) := by
  obtain ⟨C, hC, hBound⟩ := integral_norm_normalized_le hK hP hQ hPs hQs hr hMin
  refine ⟨C, hC, ?_⟩
  intro n y hy degree
  have hScale : 0 < (2 : ℝ) ^ n := zpow_pos (by norm_num) _
  have hd : ((2 : ℝ) ^ n) ^ degree = (2 : ℝ) ^ (degree * n) :=
    (zpow_mul' (2 : ℝ) degree n).symm
  simpa only [hd] using
    hBound ((2 : ℝ) ^ n * y) ((2 : ℝ) ^ n) (mul_nonneg hScale.le hy) hScale degree

/-- The physical kernel has the exact planar Jacobian in its local bound. -/
theorem norm_scaled_inverse_le {m : Symbol} {B a : ℝ} (hB : 0 ≤ B) (ha : 0 < a)
    (degree : ℤ) (hMass₀ : (∫ ξ : Plane, ‖m ξ‖) ≤ B)
    (hMass₃ : ∀ v : Plane, ‖v‖ = 1 →
      (∫ ξ : Plane, ‖(∂^{fun _ : Fin 3 => v} m) ξ‖) ≤ B) (x : Plane) :
    ‖(𝓕⁻ (fun ξ : Plane => a ^ degree • m (a⁻¹ • ξ))) x‖ ≤
      (a ^ degree * a ^ (2 : ℕ)) * (8 * B / (1 + ‖a • x‖) ^ (3 : ℕ)) := by
  have hCoeff : 0 ≤ a ^ degree := (zpow_pos ha _).le
  rw [inverse_real_smul, inverse_dilate _ ha, norm_smul_of_nonneg hCoeff,
    norm_smul_of_nonneg (pow_nonneg ha.le _), ← mul_assoc, ← SchwartzMap.fourierInv_coe]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa only [show (2 : ℝ) ^ 3 = 8 by norm_num] using
    norm_inverse_le_polynomial_decay hB (by decide : 0 < (3 : ℕ)) hMass₀ hMass₃ (a • x)

/-- The integral bound applies to an integrable kernel under every positive dilation. -/
theorem integrable_scaled_inverse (m : Symbol) {a : ℝ} (ha : 0 < a) (degree : ℤ) :
    Integrable (fun x : Plane => (𝓕⁻ (fun ξ : Plane => a ^ degree • m (a⁻¹ • ξ))) x) := by
  simp_rw [inverse_real_smul, inverse_dilate _ ha]
  have hDil : Integrable (fun x : Plane => (𝓕⁻ m) (a • x)) :=
    (𝓕⁻ m).integrable.comp_smul ha.ne'
  refine ((hDil.smul (a ^ (2 : ℕ))).smul (a ^ degree)).congr ?_
  exact Filter.Eventually.of_forall fun x => by
    simp only [Pi.smul_apply, SchwartzMap.fourierInv_coe]

theorem norm_damped_scaled_inverse_le {P Q : Plane → ℂ} {K : Set Plane}
    (hK : IsCompact K) (hP : tsupport P ⊆ K) (hQ : tsupport Q ⊆ K)
    (hPs : ContDiff ℝ ∞ P) (hQs : ContDiff ℝ ∞ Q)
    {r : ℝ} (hr : 0 < r) (hMin : ∀ ξ ∈ K, r ≤ ‖ξ‖) (N : ℕ) (hN : 0 < N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y a : ℝ), 0 ≤ Y → 0 < a → ∀ (degree : ℤ) (x : Plane),
      ‖(𝓕⁻ (fun ξ : Plane => a ^ degree • dampedProfile P Q Y (a⁻¹ • ξ))) x‖ ≤
        C * Real.exp (-(r / 2) * Y) * (a ^ degree * a ^ (2 : ℕ)) / (1 + ‖a • x‖) ^ N := by
  have hK₀ : (0 : Plane) ∉ K := fun h => (not_le_of_gt hr) (by simpa using hMin 0 h)
  obtain ⟨C₀, hC₀, hOrder₀⟩ := exists_damped_derivative_bound hK hP hQ hPs hQs hr hMin 0
  obtain ⟨CN, hCN, hOrderN⟩ := exists_damped_derivative_bound hK hP hQ hPs hQs hr hMin N
  let mass := (volume : Measure Plane).real K
  have hMass : 0 ≤ mass := ENNReal.toReal_nonneg
  let C := (2 : ℝ) ^ N * ((C₀ + CN) * mass)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  intro Y a hY ha degree x
  let E := Real.exp (-(r / 2) * Y)
  let B := (C₀ + CN) * E
  have hE : 0 ≤ E := (Real.exp_pos _).le
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let m := dampedSchwartz hK hK₀ hP hQ hPs hQs Y
  have hCoe : (m : Plane → ℂ) = dampedProfile P Q Y := rfl
  have hs : tsupport (m : Plane → ℂ) ⊆ K := by
    rw [hCoe]
    exact dampedProfile_support hK.isClosed hP hQ Y
  have h₀ : ∀ ξ ∈ K, ‖m ξ‖ ≤ B := by
    intro ξ _
    change ‖dampedProfile P Q Y ξ‖ ≤ B
    rw [← norm_iteratedFDeriv_zero (𝕜 := ℝ)]
    exact (hOrder₀ Y hY ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCN) hE)
  have hN_bd : ∀ ξ ∈ K, ‖iteratedFDeriv ℝ N (m : Plane → ℂ) ξ‖ ≤ B := by
    intro ξ _
    rw [hCoe]
    exact (hOrderN Y hY ξ).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC₀) hE)
  have hMass₀ : (∫ ξ : Plane, ‖m ξ‖) ≤ B * mass := by
    have hrestrict : (∫ ξ in K, ‖m ξ‖) = ∫ ξ : Plane, ‖m ξ‖ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro ξ hξ
      have hz : m ξ = 0 := image_eq_zero_of_notMem_tsupport fun h => hξ (hs h)
      simp [hz]
    rw [← hrestrict]
    calc
      _ ≤ ∫ _ in K, B := setIntegral_mono_on m.integrable.norm.integrableOn
        (integrableOn_const hK.measure_ne_top) hK.measurableSet h₀
      _ = B * mass := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hMassN (v : Plane) (hv : ‖v‖ = 1) :
      (∫ ξ : Plane, ‖(∂^{fun _ : Fin N => v} m) ξ‖) ≤ B * mass := by
    have hsDeriv : tsupport ((∂^{fun _ : Fin N => v} m : Symbol) : Plane → ℂ) ⊆ K :=
      (SchwartzMap.tsupport_iteratedLineDerivOp_subset (fun _ : Fin N => v) m).trans hs
    have hrestrict : (∫ ξ in K, ‖(∂^{fun _ : Fin N => v} m) ξ‖) =
        ∫ ξ : Plane, ‖(∂^{fun _ : Fin N => v} m) ξ‖ := by
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro ξ hξ
      have hz : (∂^{fun _ : Fin N => v} m) ξ = 0 :=
        image_eq_zero_of_notMem_tsupport fun h => hξ (hsDeriv h)
      change ‖(∂^{fun _ : Fin N => v} m) ξ‖ = 0
      rw [hz, norm_zero]
    rw [← hrestrict]
    calc
      _ ≤ ∫ _ in K, B := by
        refine setIntegral_mono_on (∂^{fun _ : Fin N => v} m).integrable.norm.integrableOn
          (integrableOn_const hK.measure_ne_top) hK.measurableSet fun ξ hξ => ?_
        rw [SchwartzMap.iteratedLineDerivOp_eq_iteratedFDeriv]
        apply le_trans _ (hN_bd ξ hξ)
        simpa only [hv, Finset.prod_const_one, mul_one] using
          (iteratedFDeriv ℝ N (m : Plane → ℂ) ξ).le_opNorm (fun _ : Fin N => v)
      _ = B * mass := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hCoeff : 0 ≤ a ^ degree := (zpow_pos ha _).le
  have hScaled : ‖(𝓕⁻ (fun ξ : Plane => a ^ degree • (m : Plane → ℂ) (a⁻¹ • ξ))) x‖ ≤
      (a ^ degree * a ^ (2 : ℕ)) * ((2 : ℝ) ^ N * (B * mass) / (1 + ‖a • x‖) ^ N) := by
    rw [inverse_real_smul, inverse_dilate _ ha, norm_smul_of_nonneg hCoeff,
      norm_smul_of_nonneg (pow_nonneg ha.le _), ← mul_assoc, ← SchwartzMap.fourierInv_coe]
    exact mul_le_mul_of_nonneg_left
      (norm_inverse_le_polynomial_decay (mul_nonneg hB hMass) hN hMass₀ hMassN (a • x))
      (by positivity)
  refine hScaled.trans_eq ?_
  dsimp [C, B, E]
  ring

end

end DropFormation.Manuscript.AppA.Lemma05AnnularProfiles
