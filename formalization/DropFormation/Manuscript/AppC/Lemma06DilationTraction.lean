import DropFormation.Manuscript.AppA.Lemma03PhysicalH1
import DropFormation.Manuscript.AppC.Lemma02Dilation
import DropFormation.Manuscript.AppC.Lemma02KornScale
import DropFormation.Manuscript.AppC.Lemma02TubeDecay

/-!
# Dilation of the homogeneous weak traction identity
-/

open MeasureTheory Set
open scoped InnerProductSpace

namespace DropFormation.Manuscript.AppC.Lemma06DilationTraction

open AppA.Lemma01Dilation AppA.Lemma03LocalMollify AppA.Lemma03PhysicalH1
open Lemma02Dilation Lemma02RadiusSlab Lemma02Stress Lemma02TubeDecay S08.ParameterDilation

theorem stress_radiusDilation (R p : ℝ) (A : Cartesian →L[ℝ] Cartesian) :
    stress 1 (R * p) (R • A) = R • stress 1 p A := by
  simpa only [div_one, inv_one, mul_one] using
    (stress_dilated (a := 1) (η := 1) (γ := R) (p := p) one_ne_zero A)

private theorem dilation_zero_inv {R : ℝ} (hR : 0 < R) :
    dilation (0 : Cartesian) R⁻¹ (inv_ne_zero hR.ne') = (dilation (0 : Cartesian) R hR.ne').symm := by
  apply Homeomorph.ext
  intro y
  simp only [dilation_apply, dilation_symm_apply, add_zero, sub_zero]

/-- The pushforward test has the same physical gradient and keeps support away
from the scaled axial endpoints. -/
theorem endSupportedWeakTraction_radiusDilation {R a b : ℝ} (hR : 0 < R)
    {Ω : Set Cartesian} (hΩ : MeasurableSet Ω) {p : Cartesian → ℝ}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian} (hWeak : EndSupportedWeakTraction Ω a b p A) :
    let F := dilation (0 : Cartesian) R hR.ne'
    EndSupportedWeakTraction (normalizedDomain 0 R hR.ne' Ω) (a / R) (b / R)
      (fun y => R * p (F y)) (fun y => R • A (F y)) := by
  intro F φ B hφWeak hφ hB hSupport
  let U := normalizedDomain 0 R hR.ne' Ω
  have hU : MeasurableSet U := F.continuous.measurable hΩ
  have hInv : dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne' = F.symm := dilation_zero_inv hR
  have hDom : normalizedDomain 0 R⁻¹ (inv_pos.mpr hR).ne' U = Ω := by
    change dilation (0 : Cartesian) R⁻¹ (inv_pos.mpr hR).ne' ⁻¹' (F ⁻¹' Ω) = Ω
    rw [hInv]
    ext x
    change F (F.symm x) ∈ Ω ↔ x ∈ Ω
    rw [F.apply_symm_apply]
  let v : Cartesian → Cartesian := R • (φ ∘ F.symm)
  let D : Cartesian → Cartesian →L[ℝ] Cartesian := B ∘ F.symm
  have hGr := weakDerivative_dilation 0 (inv_pos.mpr hR) hU hφWeak
  rw [hDom, hInv] at hGr
  have hV : WeakDerivative volume Ω v D := by
    have h := weakDerivative_const_smul hGr R
    have hD : (R • fun x : Cartesian => R⁻¹ • B (F.symm x)) = D := by
      funext x
      change R • (R⁻¹ • B (F.symm x)) = B (F.symm x)
      rw [smul_smul, mul_inv_cancel₀ hR.ne', one_smul]
    rw [hD] at h
    exact h
  have hVLp := memLp_comp_dilation 0 (inv_pos.mpr hR) hU hφ
  have hDLp := memLp_comp_dilation 0 (inv_pos.mpr hR) hU hB
  rw [hDom, hInv] at hVLp hDLp
  obtain ⟨K, hK, hKSub, hSupp⟩ := hSupport
  let K' : Set ℝ := (fun z : ℝ => R * z) '' K
  have hK' : IsCompact K' := hK.image (continuous_const.mul continuous_id)
  have hK'Sub : K' ⊆ Ioo a b := by
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨by simpa only [mul_comm z R] using (div_lt_iff₀ hR).mp (hKSub hz).1,
      by simpa only [mul_comm z R] using (lt_div_iff₀ hR).mp (hKSub hz).2⟩
  have hSupp' (x : Cartesian) (hx : x 2 ∉ K') : v x = 0 ∧ D x = 0 := by
    have hNot : (F.symm x) 2 ∉ K := by
      intro hy
      apply hx
      refine ⟨(F.symm x) 2, hy, ?_⟩
      simp only [F, dilation_symm_apply, sub_zero, PiLp.smul_apply, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
    obtain ⟨hV₀, hD₀⟩ := hSupp (F.symm x) hNot
    exact ⟨by simp only [v, Pi.smul_apply, Function.comp_apply, hV₀, smul_zero], hD₀⟩
  have hTest := hWeak v D hV (hVLp.const_smul R) hDLp ⟨K', hK', hK'Sub, hSupp'⟩
  let f (x : Cartesian) := frobeniusPairing (stress 1 (p x) (A x)) (D x)
  have hPair (y : Cartesian) :
      frobeniusPairing (stress 1 (R * p (F y)) (R • A (F y))) (B y) = R * f (F y) := by
    rw [stress_radiusDilation]
    simp only [f, D, Function.comp_apply, F.symm_apply_apply, frobeniusPairing, smul_apply,
      real_inner_smul_left, Finset.mul_sum]
  change (∫ y in U, frobeniusPairing (stress 1 (R * p (F y)) (R • A (F y))) (B y)) = 0
  simp_rw [hPair]
  rw [integral_const_mul, integral_dilation_on hΩ 0 hR f, show (∫ x in Ω, f x) = 0 from hTest,
    mul_zero, mul_zero]

end DropFormation.Manuscript.AppC.Lemma06DilationTraction
