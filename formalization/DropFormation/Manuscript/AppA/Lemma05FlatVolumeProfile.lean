import DropFormation.Manuscript.AppA.Lemma05FlatVolumeHomogeneity
import DropFormation.Manuscript.AppA.Lemma05FlatVolumeMoment
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The annular profiles of the whole-space Stokes symbols in Lemma A.5
-/

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace DropFormation.Manuscript.AppA.Lemma05FlatVolumeProfile

open Lemma05FlatVolumeAlgebra Lemma05FlatVolumeKernel Lemma05FlatVolumeMoment

noncomputable section

private theorem contDiff_coord (j : Fin 3) :
    ContDiff ℝ ∞ (fun ξ : Frequency => (ξ j : ℂ)) :=
  Complex.ofRealCLM.contDiff.comp (EuclideanSpace.proj (𝕜 := ℝ) j).contDiff

private theorem contDiffAt_radiusSq {ξ : Frequency} (hξ : ξ ≠ 0) :
    ContDiffAt ℝ ∞ radiusSq ξ :=
  Complex.ofRealCLM.contDiff.contDiffAt.comp ξ ((contDiffAt_norm ℝ hξ).pow 2)

private theorem contDiffAt_dot {v : Frequency → Velocity} {ξ : Frequency}
    (hv : ∀ j, ContDiffAt ℝ ∞ (fun z => v z j) ξ) :
    ContDiffAt ℝ ∞ (fun z => dot z (v z)) ξ := by
  simp only [dot, Fin.sum_univ_three]
  exact (((contDiff_coord 0).contDiffAt.mul (hv 0)).add
    ((contDiff_coord 1).contDiffAt.mul (hv 1))).add ((contDiff_coord 2).contDiffAt.mul (hv 2))

private theorem contDiffAt_fluxContract (Φ : Flux) (j : Fin 3) (ξ : Frequency) :
    ContDiffAt ℝ ∞ (fun z => fluxContract z Φ j) ξ := by
  simpa only [dot, fluxContract] using
    (contDiffAt_dot (ξ := ξ) (v := fun _ => Φ j) (fun _ => contDiffAt_const))

private theorem contDiffAt_div_complex {f g : Frequency → ℂ} {ξ : Frequency}
    (hf : ContDiffAt ℝ ∞ f ξ) (hg : ContDiffAt ℝ ∞ g ξ) (hnz : g ξ ≠ 0) :
    ContDiffAt ℝ ∞ (fun z => f z / g z) ξ := by
  simpa only [div_eq_mul_inv, Pi.inv_apply] using hf.mul (hg.inv hnz)

private theorem contDiffAt_project {v : Frequency → Velocity} {ξ : Frequency}
    (hξ : ξ ≠ 0) (hv : ∀ j, ContDiffAt ℝ ∞ (fun z => v z j) ξ) (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => project z (v z) j) ξ :=
  (hv j).sub ((contDiff_coord j).contDiffAt.mul
    (contDiffAt_div_complex (contDiffAt_dot hv) (contDiffAt_radiusSq hξ) (radiusSq_ne_zero hξ)))

/-- Smoothness away from the zero angular frequency of each scalar block of
the velocity and pressure formulas. -/
theorem blocks_contDiffAt {η : ℝ} (hη : 0 < η) {ξ : Frequency} (hξ : ξ ≠ 0)
    (f : Velocity) (Φ : Flux) (d : ℂ) (j : Fin 3) :
    ContDiffAt ℝ ∞ (fun z => velocityForce η z f j) ξ ∧
    ContDiffAt ℝ ∞ (fun z => velocityFlux η z Φ j) ξ ∧
    ContDiffAt ℝ ∞ (fun z => velocityDivergence z d j) ξ ∧
    ContDiffAt ℝ ∞ (fun z => pressureForce z f) ξ ∧
    ContDiffAt ℝ ∞ (fun z => pressureFlux z Φ) ξ ∧
    ContDiffAt ℝ ∞ (fun _ : Frequency => pressureDivergence η d) ξ := by
  have hηC : (η : ℂ) ≠ 0 := by exact_mod_cast hη.ne'
  have hQ := radiusSq_ne_zero hξ
  have hD := contDiffAt_radiusSq hξ
  have hηD : ContDiffAt ℝ ∞ (fun z => (η : ℂ) * radiusSq z) ξ := contDiffAt_const.mul hD
  have hF : ∀ j, ContDiffAt ℝ ∞ (fun _ : Frequency => f j) ξ := fun _ => contDiffAt_const
  have hΦ := fun j => contDiffAt_fluxContract Φ j ξ
  refine ⟨?_, ?_, ?_, ?_, ?_, contDiffAt_const⟩
  · exact contDiffAt_div_complex (contDiffAt_project hξ hF j) hηD (mul_ne_zero hηC hQ)
  · exact contDiffAt_div_complex (contDiffAt_const.mul (contDiffAt_project hξ hΦ j)) hηD (mul_ne_zero hηC hQ)
  · exact contDiffAt_div_complex
      ((contDiffAt_const.mul (contDiff_coord j).contDiffAt).mul contDiffAt_const) hD hQ
  · exact contDiffAt_div_complex (contDiffAt_const.mul (contDiffAt_dot hF)) hD hQ
  · exact contDiffAt_div_complex (contDiffAt_dot hΦ) hD hQ

private theorem contDiff_cutoff_mul {χ m : Frequency → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχ₀ : (0 : Frequency) ∉ tsupport χ)
    (hm : ∀ ξ : Frequency, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) :
    ContDiff ℝ ∞ (fun ξ : Frequency => χ ξ * m ξ) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    apply ContDiffAt.congr_of_eventuallyEq (contDiffAt_const (c := (0 : ℂ)))
    filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hχ₀] with z hz
    simp [image_eq_zero_of_notMem_tsupport hz]
  · exact hχ.contDiffAt.mul (hm ξ hξ)

/-- A smooth compact annular cutoff times one of the actual degree symbols. -/
def cutoffSchwartz {χ m : Frequency → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχK : HasCompactSupport χ) (hχ₀ : (0 : Frequency) ∉ tsupport χ)
    (hm : ∀ ξ : Frequency, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) : Symbol :=
  HasCompactSupport.toSchwartzMap (f := fun ξ => χ ξ * m ξ)
    (HasCompactSupport.mul_right (f' := m) hχK) (contDiff_cutoff_mul hχ hχ₀ hm)

theorem cutoffSchwartz_eventually_zero {χ m : Frequency → ℂ} (hχ : ContDiff ℝ ∞ χ)
    (hχK : HasCompactSupport χ) (hχ₀ : (0 : Frequency) ∉ tsupport χ)
    (hm : ∀ ξ : Frequency, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) :
    (cutoffSchwartz hχ hχK hχ₀ hm : Frequency → ℂ) =ᶠ[𝓝 0] 0 := by
  filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hχ₀] with ξ hξ
  change χ ξ * m ξ = 0
  rw [image_eq_zero_of_notMem_tsupport hξ, zero_mul]

/-- A compact annular cutoff of a homogeneous input block, at its physical frequency. -/
theorem angularInverse_actual_cutoff_decay {χ m : Frequency → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχK : HasCompactSupport χ)
    (hχ₀ : (0 : Frequency) ∉ tsupport χ)
    (hm : ∀ ξ : Frequency, ξ ≠ 0 → ContDiffAt ℝ ∞ m ξ) (q : ℤ)
    (hHom : ∀ (a : ℝ), 0 < a → ∀ ξ : Frequency, ξ ≠ 0 → m (a • ξ) = a ^ q • m ξ)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ∀ x : Frequency,
      ‖angularInverse (fun ξ => χ (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) x‖ ≤
        C * (2 : ℝ) ^ ((3 + q) * n) / (1 + (2 : ℝ) ^ n * ‖x‖) ^ N := by
  obtain ⟨C, hC, hBound⟩ := dyadic_kernel_decay (cutoffSchwartz hχ hχK hχ₀ hm) q N
  refine ⟨C, hC, fun n x => ?_⟩
  rw [show (fun ξ => χ (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) =
      fun ξ => ((2 : ℝ) ^ n) ^ q • cutoffSchwartz hχ hχK hχ₀ hm (((2 : ℝ) ^ n)⁻¹ • ξ) from ?_]
  · exact hBound n x
  funext ξ
  let a := (2 : ℝ) ^ n
  have ha : 0 < a := zpow_pos (by norm_num) _
  change χ (a⁻¹ • ξ) * m ξ = a ^ q • (χ (a⁻¹ • ξ) * m (a⁻¹ • ξ))
  by_cases hξ : ξ = 0
  · subst ξ
    rw [smul_zero, image_eq_zero_of_notMem_tsupport hχ₀, zero_mul, smul_zero]
  · have hReverse : a • (a⁻¹ • ξ) = ξ := by rw [smul_smul, mul_inv_cancel₀ ha.ne', one_smul]
    have hScale : m ξ = a ^ q • m (a⁻¹ • ξ) :=
      (congrArg m hReverse.symm).trans (hHom a ha _ (smul_ne_zero (inv_ne_zero ha.ne') hξ))
    rw [hScale]
    simp only [Complex.real_smul]
    ring


/-- The annular kernel estimate applied to each of the six Stokes input blocks. -/
theorem block_angularInverse_decay {η : ℝ} (hη : 0 < η) {χ : Frequency → ℂ}
    (hχ : ContDiff ℝ ∞ χ) (hχK : HasCompactSupport χ)
    (hχ₀ : (0 : Frequency) ∉ tsupport χ)
    (f : Velocity) (Φ : Flux) (d : ℂ) (j : Fin 3) (N : ℕ) :
    let bounded (m : Frequency → ℂ) (q : ℤ) :=
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℤ, ∀ x : Frequency,
        ‖angularInverse (fun ξ => χ (((2 : ℝ) ^ n)⁻¹ • ξ) * m ξ) x‖ ≤
          C * (2 : ℝ) ^ ((3 + q) * n) / (1 + (2 : ℝ) ^ n * ‖x‖) ^ N
    bounded (fun ξ => velocityForce η ξ f j) (-2) ∧
    bounded (fun ξ => velocityFlux η ξ Φ j) (-1) ∧
    bounded (fun ξ => velocityDivergence ξ d j) (-1) ∧
    bounded (fun ξ => pressureForce ξ f) (-1) ∧
    bounded (fun ξ => pressureFlux ξ Φ) 0 ∧
    bounded (fun _ => pressureDivergence η d) 0 := by
  dsimp only
  have hDiff := fun ξ hξ => blocks_contDiffAt hη (ξ := ξ) hξ f Φ d j
  have hOrder := fun a ha ξ hξ => block_orders hη (a := a) ha (ξ := ξ) hξ f Φ d j
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine angularInverse_actual_cutoff_decay hχ hχK hχ₀
      (fun ξ hξ => (hDiff ξ hξ).1) (-2) (fun a ha ξ hξ => ?_) N
    simpa only [Complex.real_smul, Complex.ofReal_zpow] using (hOrder a ha ξ hξ).1
  · refine angularInverse_actual_cutoff_decay hχ hχK hχ₀
      (fun ξ hξ => (hDiff ξ hξ).2.1) (-1) (fun a ha ξ hξ => ?_) N
    simpa only [Complex.real_smul, Complex.ofReal_zpow] using (hOrder a ha ξ hξ).2.1
  · refine angularInverse_actual_cutoff_decay hχ hχK hχ₀
      (fun ξ hξ => (hDiff ξ hξ).2.2.1) (-1) (fun a ha ξ hξ => ?_) N
    simpa only [Complex.real_smul, Complex.ofReal_zpow] using (hOrder a ha ξ hξ).2.2.1
  · refine angularInverse_actual_cutoff_decay hχ hχK hχ₀
      (fun ξ hξ => (hDiff ξ hξ).2.2.2.1) (-1) (fun a ha ξ hξ => ?_) N
    simpa only [Complex.real_smul, Complex.ofReal_zpow] using (hOrder a ha ξ hξ).2.2.2.1
  · refine angularInverse_actual_cutoff_decay hχ hχK hχ₀
      (fun ξ hξ => (hDiff ξ hξ).2.2.2.2.1) 0 (fun a ha ξ hξ => ?_) N
    simpa only [zpow_zero, one_smul] using (hOrder a ha ξ hξ).2.2.2.2.1
  · refine angularInverse_actual_cutoff_decay hχ hχK hχ₀
      (fun ξ hξ => (hDiff ξ hξ).2.2.2.2.2) 0 (fun a _ _ _ => ?_) N
    simp only [zpow_zero, one_smul]

end

end DropFormation.Manuscript.AppA.Lemma05FlatVolumeProfile
