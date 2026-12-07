import DropFormation.Manuscript.AppA.Lemma02WeakRigid
import DropFormation.Manuscript.AppB.Lemma01MeanSubtraction
import DropFormation.Manuscript.AppB.Lemma01VectorPairing
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Eliminating the rigid kernel on the local slab

Axial rotations and zero azimuthal velocity leave only an axial translation
among rigid motions on the slab. The zero axial mean removes that translation.
-/

namespace DropFormation.Manuscript.AppB.Lemma01RigidKernel

open Filter MeasureTheory Set
open AppA.Lemma02Korn AppA.Lemma02WeakRigid AppA.Lemma03LocalMollify
open Lemma01MeanSubtraction Lemma01OrthogonalAction Lemma01VectorPairing ScreenedPressureSlab

theorem isConnected_unitSlab {h : ℝ → ℝ} {a : ℝ} (ha : 0 < a)
    (hh : ∀ z ∈ Ioo (-a) a, 0 < h z) (hc : ContinuousOn h (Ioo (-a) a)) :
    IsConnected (unitSlab h a) := by
  let S : Set (Transverse × ℝ) := Metric.ball 0 1 ×ˢ Ioo (-a) a
  let F (v : Transverse × ℝ) : Cartesian :=
    WithLp.toLp 2 ![h v.2 * v.1 0, h v.2 * v.1 1, v.2]
  have hFz (v : Transverse × ℝ) : F v 2 = v.2 := rfl
  have hFt (v : Transverse × ℝ) : transversePart (F v) = h v.2 • v.1 := by
    ext i
    fin_cases i <;> rfl
  have hCont : ContinuousOn F S := by
    have hHeight : ContinuousOn (fun v : Transverse × ℝ => h v.2) S :=
      hc.comp continuous_snd.continuousOn (fun _ hv => hv.2)
    have hCoord (j : Fin 2) : Continuous (fun v : Transverse × ℝ => v.1 j) :=
      (PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) j).comp continuous_fst
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp_continuousOn
    rw [continuousOn_pi]
    intro i
    fin_cases i
    · exact hHeight.mul (hCoord 0).continuousOn
    · exact hHeight.mul (hCoord 1).continuousOn
    · exact continuous_snd.continuousOn
  have hS : IsConnected S := ((convex_ball (0 : Transverse) 1).prod (convex_Ioo (-a) a)).isConnected
    ⟨(0, 0), Metric.mem_ball_self zero_lt_one, neg_lt_zero.mpr ha, ha⟩
  have hImage : F '' S = unitSlab h a := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      have hz : v.2 ∈ Ioo (-a) a := hv.2
      have hr : ‖v.1‖ < 1 := by simpa only [Metric.mem_ball, dist_zero_right] using hv.1
      change |F v 2| < a ∧ ‖transversePart (F v)‖ < h (F v 2)
      rw [hFz, hFt, norm_smul, Real.norm_of_nonneg (hh _ hz).le]
      exact ⟨abs_lt.mpr hz, by simpa only [mul_one] using mul_lt_mul_of_pos_left hr (hh _ hz)⟩
    · intro hx
      have hz : x 2 ∈ Ioo (-a) a := abs_lt.mp hx.1
      have hhx := hh _ hz
      let v : Transverse × ℝ := ((h (x 2))⁻¹ • transversePart x, x 2)
      refine ⟨v, ⟨?_, hz⟩, ?_⟩
      · change dist ((h (x 2))⁻¹ • transversePart x) 0 < 1
        rw [dist_zero_right]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hhx.le), ← div_eq_inv_mul]
        exact (div_lt_one hhx).mpr hx.2
      · have hT : transversePart (F v) = transversePart x := by
          rw [hFt]
          change h (x 2) • ((h (x 2))⁻¹ • transversePart x) = _
          rw [smul_smul, mul_inv_cancel₀ hhx.ne', one_smul]
        ext i
        fin_cases i
        · exact congrArg (fun w : Transverse => w 0) hT
        · exact congrArg (fun w : Transverse => w 1) hT
        · rfl
  rw [← hImage]
  exact hS.image F hCont

private theorem affine_axisymmetric_ae {h : ℝ → ℝ} {a : ℝ}
    (hOpen : IsOpen (unitSlab h a)) {u : Cartesian → Cartesian}
    {A : Cartesian →L[ℝ] Cartesian} {b : Cartesian}
    (hAff : u =ᵐ[volume.restrict (unitSlab h a)] fun x => A x + b)
    (hRot : ∀ θ : ℝ, ∀ᵐ x ∂volume.restrict (unitSlab h a),
      u (rotateCartesian θ x) = rotateCartesian θ (u x)) :
    CartesianAxisymmetricOn (unitSlab h a) (fun x => A x + b) := by
  intro x hx θ
  let R := rotation (θ : Real.Angle)
  have hMeasure := measurePreserving_unitSlab_restrict R hOpen.measurableSet
    (rotation_mem_unitSlab (θ : Real.Angle) h a)
  have hPull := hMeasure.quasiMeasurePreserving.ae_eq_comp hAff
  have hAE : (fun y => A (R y) + b) =ᵐ[volume.restrict (unitSlab h a)] (fun y => R (A y + b)) := by
    filter_upwards [hRot θ, hAff, hPull] with y hy hAy hRy
    change u (R y) = A (R y) + b at hRy
    rw [← hRy, ← hAy]
    exact hy
  have hF : Continuous (fun y => A y + b) := A.continuous.add continuous_const
  exact Measure.eqOn_open_of_ae_eq hAE hOpen ((A.continuous.comp R.continuous).add continuous_const).continuousOn
    (R.continuous.comp hF).continuousOn hx

private theorem affine_swirlFree_ae {h : ℝ → ℝ} {a : ℝ}
    (hOpen : IsOpen (unitSlab h a)) {u : Cartesian → Cartesian}
    {A : Cartesian →L[ℝ] Cartesian} {b : Cartesian}
    (hAff : u =ᵐ[volume.restrict (unitSlab h a)] fun x => A x + b)
    (hSwirl : ∀ᵐ x ∂volume.restrict (unitSlab h a), -x 1 * u x 0 + x 0 * u x 1 = 0) :
    ∀ x ∈ unitSlab h a, -x 1 * (A x + b) 0 + x 0 * (A x + b) 1 = 0 := by
  let g := fun x : Cartesian => -x 1 * (A x + b) 0 + x 0 * (A x + b) 1
  have hg : g =ᵐ[volume.restrict (unitSlab h a)] fun _ => 0 := by
    filter_upwards [hSwirl, hAff] with x hx hAx
    change -x 1 * (A x + b) 0 + x 0 * (A x + b) 1 = 0
    rw [← hAx]
    exact hx
  have hCoord (j : Fin 3) : Continuous (fun x : Cartesian => x j) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) j
  have hAffCont : Continuous (fun x : Cartesian => A x + b) := A.continuous.add continuous_const
  have hCont : Continuous g := ((hCoord 1).neg.mul ((hCoord 0).comp hAffCont)).add
    ((hCoord 0).mul ((hCoord 1).comp hAffCont))
  exact fun x hx => Measure.eqOn_open_of_ae_eq hg hOpen hCont.continuousOn continuous_const.continuousOn hx

set_option maxHeartbeats 800000 in
/-- Axisymmetry at two points of the axis replaces periodicity in the local rigid-motion argument. -/
theorem rigid_eq_axial_on_unitSlab {h : ℝ → ℝ} {a : ℝ} {A : Cartesian →L[ℝ] Cartesian}
    {b : Cartesian} (ha : (1 / 2 : ℝ) ≤ a)
    (hh : ∀ z ∈ Ioo (-a) a, (9 / 10 : ℝ) ≤ h z) (hStrain : strain A = 0)
    (hRot : CartesianAxisymmetricOn (unitSlab h a) (fun x => A x + b))
    (hSwirl : ∀ x ∈ unitSlab h a, -x 1 * (A x + b) 0 + x 0 * (A x + b) 1 = 0) :
    A = 0 ∧ ∃ c : ℝ, b = c • axialUnit := by
  let t : ℝ := 1 / 8
  let e₀ : Cartesian := EuclideanSpace.single 0 1
  have hBall := closedBall_subset_unitSlab ha hh
  have hZero : meridianPoint 0 0 = (0 : Cartesian) := by
    ext i
    fin_cases i <;> rfl
  have hAx : meridianPoint 0 t = t • axialUnit := by
    ext i
    fin_cases i <;> simp [meridianPoint, axialUnit, PiLp.smul_apply, smul_eq_mul]
  have hMer : meridianPoint t 0 = t • e₀ := by
    ext i
    fin_cases i <;> simp [meridianPoint, e₀, PiLp.smul_apply, smul_eq_mul]
  have hNorm (j : Fin 3) : ‖t • (EuclideanSpace.single j 1 : Cartesian)‖ = t := by
    rw [norm_smul, PiLp.norm_single, Real.norm_of_nonneg (by norm_num : 0 ≤ t), norm_one, mul_one]
  have hZeroIn : meridianPoint 0 0 ∈ unitSlab h a := by
    rw [hZero]
    exact hBall (Metric.mem_closedBall_self (by norm_num))
  have hAxIn : meridianPoint 0 t ∈ unitSlab h a := by
    apply hBall
    rw [hAx, Metric.mem_closedBall, dist_zero_right, axialUnit, hNorm]
    norm_num [t]
  have hMerIn : meridianPoint t 0 ∈ unitSlab h a := by
    apply hBall
    rw [hMer, Metric.mem_closedBall, dist_zero_right, show e₀ = EuclideanSpace.single 0 1 from rfl, hNorm]
    norm_num [t]
  have hFixed (z : ℝ) (hz : meridianPoint 0 z ∈ unitSlab h a) :
      (A (meridianPoint 0 z) + b) 0 = 0 ∧ (A (meridianPoint 0 z) + b) 1 = 0 := by
    have hFix : rotateCartesian Real.pi (meridianPoint 0 z) = meridianPoint 0 z := by
      simp [rotateCartesian, meridianPoint]
    have h := hRot _ hz Real.pi
    rw [hFix] at h
    constructor
    · have h0 := congrArg (fun p : Cartesian => p 0) h
      simp [rotateCartesian] at h0
      simp only [PiLp.add_apply]
      linarith only [h0]
    · have h1 := congrArg (fun p : Cartesian => p 1) h
      simp [rotateCartesian] at h1
      simp only [PiLp.add_apply]
      linarith only [h1]
  have hb := hFixed 0 hZeroIn
  rw [hZero, map_zero, zero_add] at hb
  have hAt := hFixed t hAxIn
  rw [hAx, map_smul] at hAt
  have hA0 : A axialUnit 0 = 0 := by
    have h := hAt.1
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb.1, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num [t])
  have hA1 : A axialUnit 1 = 0 := by
    have h := hAt.2
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb.2, add_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num [t])
  have hA2 : A axialUnit 2 = 0 := by
    have h := strain_entry A 2 2
    rw [hStrain] at h
    change (0 : ℝ) = (A axialUnit 2 + A axialUnit 2) / 2 at h
    linarith
  have hA : A axialUnit = 0 := by
    ext i
    fin_cases i <;> assumption
  have hPeriod : A ((1 : ℝ) • axialUnit) + b = A 0 + b := by simp [hA]
  have hMerSwirl : (A (meridianPoint t 0) + b) 1 = 0 := by
    have h := hSwirl _ hMerIn
    simp only [meridianPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_zero, zero_mul, zero_add] at h
    exact (mul_eq_zero.mp h).resolve_left (by norm_num [t])
  exact periodic_rigid_eq_axial (L := 1) (r := t) (z := 0) one_ne_zero (by norm_num [t])
    hStrain hPeriod hRot hZeroIn hMerSwirl

set_option maxHeartbeats 800000 in
/-- The local rigid kernel vanishes under almost-everywhere axial symmetry and zero swirl. -/
theorem weak_rigid_kernel_eq_zero_ae {h : ℝ → ℝ} {a : ℝ} {u : Cartesian → Cartesian}
    {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (ha : (1 / 2 : ℝ) ≤ a) (hh : ∀ z ∈ Ioo (-a) a, (9 / 10 : ℝ) ≤ h z)
    (hOpen : IsOpen (unitSlab h a)) (hConn : IsConnected (unitSlab h a))
    (hVol : 0 < volume.real (unitSlab h a))
    (hu : MemLp u 2 (volume.restrict (unitSlab h a)))
    (hD : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hWeak : WeakDerivative volume (unitSlab h a) u D)
    (hStrain : ∀ᵐ x ∂volume.restrict (unitSlab h a), strain (D x) = 0)
    (hRot : ∀ θ : ℝ, ∀ᵐ x ∂volume.restrict (unitSlab h a),
      u (rotateCartesian θ x) = rotateCartesian θ (u x))
    (hSwirl : ∀ᵐ x ∂volume.restrict (unitSlab h a), -x 1 * u x 0 + x 0 * u x 1 = 0)
    (hMean : (∫ x in unitSlab h a, u x 2) = 0) :
    (u =ᵐ[volume.restrict (unitSlab h a)] 0) ∧ (D =ᵐ[volume.restrict (unitSlab h a)] 0) := by
  obtain ⟨A, b, hA, hAff, hConst⟩ := exists_rigid_of_weak_strain_zero hOpen hConn hu hD hWeak hStrain
  obtain ⟨hA₀, c, hbc⟩ := rigid_eq_axial_on_unitSlab ha hh hA
    (affine_axisymmetric_ae hOpen hAff hRot) (affine_swirlFree_ae hOpen hAff hSwirl)
  have hTranslate : u =ᵐ[volume.restrict (unitSlab h a)] fun _ => c • axialUnit := by
    simpa only [hA₀, hbc, zero_apply, zero_add] using hAff
  have hAxial : (fun x => u x 2) =ᵐ[volume.restrict (unitSlab h a)] fun _ => c := by
    filter_upwards [hTranslate] with x hx
    rw [hx]
    simp [axialUnit, PiLp.smul_apply, smul_eq_mul]
  rw [integral_congr_ae hAxial, setIntegral_const, smul_eq_mul] at hMean
  have hc := (mul_eq_zero.mp hMean).resolve_left hVol.ne'
  constructor
  · simpa only [hc, zero_smul, Pi.zero_def] using hTranslate
  · simpa only [hA₀, Pi.zero_def] using hConst

/-- Pointwise swirl-free axisymmetry also eliminates the local weak rigid kernel. -/
theorem weak_rigid_kernel_eq_zero {h : ℝ → ℝ} {a : ℝ} {u : Cartesian → Cartesian}
    {D : Cartesian → Cartesian →L[ℝ] Cartesian}
    (ha : (1 / 2 : ℝ) ≤ a) (hh : ∀ z ∈ Ioo (-a) a, (9 / 10 : ℝ) ≤ h z)
    (hOpen : IsOpen (unitSlab h a)) (hConn : IsConnected (unitSlab h a))
    (hVol : 0 < volume.real (unitSlab h a))
    (hu : MemLp u 2 (volume.restrict (unitSlab h a)))
    (hD : MemLp D 2 (volume.restrict (unitSlab h a)))
    (hWeak : WeakDerivative volume (unitSlab h a) u D)
    (hStrain : ∀ᵐ x ∂volume.restrict (unitSlab h a), strain (D x) = 0)
    (hRot : CartesianAxisymmetricOn (unitSlab h a) u)
    (hSwirl : ∀ x ∈ unitSlab h a, -x 1 * u x 0 + x 0 * u x 1 = 0)
    (hMean : (∫ x in unitSlab h a, u x 2) = 0) :
    (u =ᵐ[volume.restrict (unitSlab h a)] 0) ∧ (D =ᵐ[volume.restrict (unitSlab h a)] 0) :=
  weak_rigid_kernel_eq_zero_ae ha hh hOpen hConn hVol hu hD hWeak hStrain
    (fun θ => (ae_restrict_mem hOpen.measurableSet).mono fun x hx => hRot x hx θ)
    ((ae_restrict_mem hOpen.measurableSet).mono hSwirl) hMean

end DropFormation.Manuscript.AppB.Lemma01RigidKernel
