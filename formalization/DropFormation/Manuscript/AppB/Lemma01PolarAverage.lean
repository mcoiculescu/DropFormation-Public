import DropFormation.Definitions.AxisymmetricDivergence
import DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Averaging the lateral traction in Lemma B.1

The basis on each circle is radial, angular, and axial. Reflection changes
the sign of the angular component, and Haar translation gives the same
radial and axial means at every angle.
-/

namespace DropFormation.Manuscript.AppB.Lemma01PolarAverage

open Filter MeasureTheory Set Lemma01OrthogonalAction
open scoped InnerProductSpace Topology

noncomputable section

/-- The point at angle `θ` in the lateral circle of the graph at `z`. -/
def wallPoint (h : ℝ → ℝ) (θ : Real.Angle) (z : ℝ) : Cartesian :=
  rotation θ (meridianPoint (h z) z)

theorem wallPoint_eq (h : ℝ → ℝ) (θ : Real.Angle) (z : ℝ) :
    wallPoint h θ z = WithLp.toLp 2 ![h z * θ.cos, h z * θ.sin, z] := by
  induction θ using Real.Angle.induction_on with
  | h θ => simp [wallPoint, rotation_real, rotateCartesian, meridianPoint, mul_comm]

/-- The rotated unit vectors, indexed by radial, angular, and axial coordinate. -/
def wallBasis (θ : Real.Angle) (i : Fin 3) : Cartesian :=
  rotation θ (EuclideanSpace.single i 1)

/-- Pull the Cartesian traction back to its components in the polar basis. -/
def polarPullback (h : ℝ → ℝ) (g : Cartesian → Cartesian) (θ : Real.Angle) (z : ℝ) : Cartesian :=
  rotation (-θ) (g (wallPoint h θ z))

theorem polarPullback_apply (h : ℝ → ℝ) (g : Cartesian → Cartesian) (θ : Real.Angle) (z : ℝ)
    (i : Fin 3) : polarPullback h g θ z i = ⟪wallBasis θ i, g (wallPoint h θ z)⟫_ℝ := by
  have hpair := (rotation θ).inner_map_map (EuclideanSpace.single i (1 : ℝ))
    (rotation (-θ) (g (wallPoint h θ z)))
  rw [← rotation_add, add_neg_cancel, rotation_zero,
    EuclideanSpace.inner_single_left, map_one, one_mul] at hpair
  exact hpair.symm

/-- The average of a vector and its meridian reflection. -/
def polarProjection (v : Cartesian) : Cartesian := (1 / 2 : ℝ) • (v + reflection v)

theorem polarProjection_eq (v : Cartesian) :
    polarProjection v = WithLp.toLp 2 ![v 0, 0, v 2] := by
  ext i
  fin_cases i <;> simp [polarProjection, reflection_apply, PiLp.smul_apply, PiLp.add_apply] <;> ring

private theorem continuous_polarProjection : Continuous polarProjection := by
  change Continuous (fun v : Cartesian => (1 / 2 : ℝ) • (v + reflection v))
  exact (continuous_id.add reflection.continuous).const_smul (1 / 2 : ℝ)

private theorem polarProjection_sub (u v : Cartesian) :
    polarProjection (u - v) = polarProjection u - polarProjection v := by
  unfold polarProjection
  rw [map_sub, ← smul_sub]
  congr 1
  abel

private theorem norm_polarProjection_le (v : Cartesian) : ‖polarProjection v‖ ≤ ‖v‖ := by
  rw [polarProjection, norm_smul]
  calc
    _ ≤ ‖(1 / 2 : ℝ)‖ * (‖v‖ + ‖reflection v‖) :=
      mul_le_mul_of_nonneg_left (norm_add_le _ _) (norm_nonneg _)
    _ = _ := by rw [reflection.norm_map, Real.norm_eq_abs]; norm_num; ring

/-- The polar components of the full orthogonal average on a lateral circle. -/
def polarMean (f : Real.Angle → ℝ → Cartesian) (z : ℝ) : Cartesian :=
  ∫ θ, polarProjection (f θ z) ∂angleHaar

private theorem integrable_angle {f : Real.Angle → Cartesian} (hf : Continuous f) :
    Integrable f angleHaar :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integrable_polarProjection {f : Real.Angle → ℝ → Cartesian} {z : ℝ}
    (hf : Continuous (f · z)) : Integrable (fun θ => polarProjection (f θ z)) angleHaar :=
  integrable_angle (continuous_polarProjection.comp hf)

theorem polarMean_components {f : Real.Angle → ℝ → Cartesian} {z : ℝ}
    (hf : Continuous (f · z)) :
    polarMean f z = WithLp.toLp 2 ![∫ θ, f θ z 0 ∂angleHaar, 0, ∫ θ, f θ z 2 ∂angleHaar] := by
  ext i
  let p : Cartesian →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 3 => ℝ) i
  have he := (p.integral_comp_comm (integrable_polarProjection hf)).symm
  change (polarMean f z) i = ∫ θ, (polarProjection (f θ z)) i ∂angleHaar at he
  rw [he]
  fin_cases i <;> simp [polarProjection_eq]

/-- Averaging the rotation and reflection translates gives the same polar mean at every angle. -/
theorem integral_orthogonal_orbit_eq_polarMean {f : Real.Angle → ℝ → Cartesian} {z : ℝ}
    (hf : Continuous (f · z)) (θ : Real.Angle) :
    (∫ φ, (1 / 2 : ℝ) • (f (φ + θ) z + reflection (f (φ - θ) z)) ∂angleHaar) =
      polarMean f z := by
  have hA : Integrable (fun φ => f (φ + θ) z) angleHaar :=
    integrable_angle (hf.comp (continuous_id.add_const θ))
  have hB : Integrable (fun φ => reflection (f (φ - θ) z)) angleHaar := by
    have hShift : Continuous (fun φ : Real.Angle => φ - θ) := continuous_id.sub continuous_const
    have hCont : Continuous (fun φ : Real.Angle => reflection (f (φ - θ) z)) := by
      change Continuous (reflection ∘ (fun φ => f φ z) ∘ fun φ : Real.Angle => φ - θ)
      exact reflection.continuous.comp (hf.comp hShift)
    exact integrable_angle hCont
  have hA' : Integrable (f · z) angleHaar := integrable_angle hf
  have hB' : Integrable (fun φ => reflection (f φ z)) angleHaar :=
    integrable_angle (reflection.continuous.comp hf)
  rw [polarMean, integral_smul, integral_add hA hB]
  change _ = ∫ φ, (1 / 2 : ℝ) • (f φ z + reflection (f φ z)) ∂angleHaar
  have hShiftA : (∫ φ, f (φ + θ) z ∂angleHaar) = ∫ φ, f φ z ∂angleHaar :=
    integral_add_right_eq_self (μ := angleHaar) (fun φ => f φ z) θ
  have hShiftB : (∫ φ, reflection (f (φ - θ) z) ∂angleHaar) = ∫ φ, reflection (f φ z) ∂angleHaar := by
    simpa only [sub_eq_add_neg] using
      integral_add_right_eq_self (μ := angleHaar) (fun φ => reflection (f φ z)) (-θ)
  rw [integral_smul, integral_add hA' hB', hShiftA, hShiftB]

theorem norm_polarMean_le {f : Real.Angle → ℝ → Cartesian} {z K : ℝ}
    (hK : ∀ θ, ‖f θ z‖ ≤ K) : ‖polarMean f z‖ ≤ K := by
  unfold polarMean
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := angleHaar)
      (Eventually.of_forall fun θ => (norm_polarProjection_le (f θ z)).trans (hK θ))

/-- Averaging preserves the bound on polar increments, including Hölder bounds in the axial variable. -/
theorem norm_polarMean_sub_le {f : Real.Angle → ℝ → Cartesian} {z w K : ℝ}
    (hz : Continuous (f · z)) (hw : Continuous (f · w))
    (hK : ∀ θ, ‖f θ z - f θ w‖ ≤ K) : ‖polarMean f z - polarMean f w‖ ≤ K := by
  rw [polarMean, polarMean, ← integral_sub (integrable_polarProjection hz) (integrable_polarProjection hw)]
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := angleHaar) (Eventually.of_forall fun θ => by
      rw [← polarProjection_sub]
      exact (norm_polarProjection_le _).trans (hK θ))

theorem hasDerivAt_polarMean {f g : Real.Angle → ℝ → Cartesian} {I : Set ℝ} {z K : ℝ}
    (hI : I ∈ 𝓝 z) (hz : z ∈ I) (hF : ∀ u ∈ I, Continuous (f · u))
    (hG : Continuous (g · z)) (hBound : ∀ θ u, u ∈ I → ‖g θ u‖ ≤ K)
    (hDeriv : ∀ θ u, u ∈ I → HasDerivAt (f θ) (g θ u) u) :
    HasDerivAt (polarMean f) (polarMean g z) z := by
  let F (u : ℝ) (θ : Real.Angle) := polarProjection (f θ u)
  let F' (u : ℝ) (θ : Real.Angle) := polarProjection (g θ u)
  have hCont (u : ℝ) (hu : u ∈ I) : Continuous (F u) := continuous_polarProjection.comp (hF u hu)
  have hMeas : ∀ᶠ u in 𝓝 z, AEStronglyMeasurable (F u) angleHaar :=
    eventually_of_mem hI fun u hu => (hCont u hu).aestronglyMeasurable
  have hGMeas : AEStronglyMeasurable (F' z) angleHaar :=
    (continuous_polarProjection.comp hG).aestronglyMeasurable
  have hBound' : ∀ᵐ θ ∂angleHaar, ∀ u ∈ I, ‖F' u θ‖ ≤ K :=
    Eventually.of_forall fun θ u hu => (norm_polarProjection_le (g θ u)).trans (hBound θ u hu)
  have hDeriv' : ∀ᵐ θ ∂angleHaar, ∀ u ∈ I, HasDerivAt (F · θ) (F' u θ) u := by
    apply Eventually.of_forall
    intro θ u hu
    have hBase := hDeriv θ u hu
    have hR : HasDerivAt (fun t => reflection (f θ t)) (reflection (g θ u)) u := by
      let L := reflection.toContinuousLinearEquiv.toContinuousLinearMap
      change HasDerivAt (L ∘ f θ) (L (g θ u)) u
      exact (L.hasFDerivAt (x := f θ u)).comp_hasDerivAt u hBase
    exact (hBase.add hR).const_smul (1 / 2 : ℝ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le hI hMeas
    (integrable_angle (hCont z hz)) hGMeas hBound' (integrable_const K) hDeriv').2

/-- Axial differentiation commutes with the polar mean on an open axial interval. -/
theorem iteratedDeriv_polarMean_eqOn {f : Real.Angle → ℝ → Cartesian} {I : Set ℝ}
    (hI : IsOpen I) (k : ℕ)
    (hCont : ∀ j ≤ k, ∀ u ∈ I, Continuous (fun θ => iteratedDeriv j (f θ) u))
    (hBound : ∀ j ≤ k, ∃ K : ℝ, ∀ θ u, u ∈ I → ‖iteratedDeriv j (f θ) u‖ ≤ K)
    (hDeriv : ∀ j < k, ∀ θ u, u ∈ I → HasDerivAt (iteratedDeriv j (f θ))
      (iteratedDeriv (j + 1) (f θ) u) u) :
    EqOn (iteratedDeriv k (polarMean f)) (polarMean (fun θ => iteratedDeriv k (f θ))) I := by
  induction k with
  | zero =>
    intro u _
    simp only [iteratedDeriv_zero]
  | succ k ih =>
    have hPrev := ih (fun j hj => hCont j (hj.trans (Nat.le_succ k)))
      (fun j hj => hBound j (hj.trans (Nat.le_succ k)))
      (fun j hj => hDeriv j (hj.trans (Nat.lt_succ_self k)))
    obtain ⟨K, hK⟩ := hBound (k + 1) le_rfl
    intro z hz
    have hN := hI.mem_nhds hz
    have hMean := hasDerivAt_polarMean (f := fun θ => iteratedDeriv k (f θ))
      (g := fun θ => iteratedDeriv (k + 1) (f θ)) hN hz (hCont k (Nat.le_succ k))
      (hCont (k + 1) le_rfl z hz) hK (hDeriv k (Nat.lt_succ_self k))
    rw [iteratedDeriv_succ]
    exact (hMean.congr_of_eventuallyEq (eventually_of_mem hN fun _ hu => hPrev hu)).deriv

private theorem inner_polarProjection_of_swirlFree {v w : Cartesian} (hw : w 1 = 0) :
    ⟪w, polarProjection v⟫_ℝ = ⟪w, v⟫_ℝ := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, polarProjection_eq, hw]

/-- The pairing against a constant swirl-free polar test is preserved by averaging. -/
theorem integral_inner_polarMean_eq {f : Real.Angle → ℝ → Cartesian} {z : ℝ} {w : Cartesian}
    (hf : Continuous (f · z)) (hw : w 1 = 0) :
    ⟪w, polarMean f z⟫_ℝ = ∫ θ, ⟪w, f θ z⟫_ℝ ∂angleHaar := by
  have hi := ((innerSL ℝ w).integral_comp_comm (integrable_polarProjection hf)).symm
  change ⟪w, polarMean f z⟫_ℝ = ∫ θ, ⟪w, polarProjection (f θ z)⟫_ℝ ∂angleHaar at hi
  simpa only [inner_polarProjection_of_swirlFree hw] using hi

/-- The polar average can be transferred between data and test in the circle pairing. -/
theorem integral_polarMean_adjoint {f g : Real.Angle → ℝ → Cartesian} {z : ℝ}
    (hf : Continuous (f · z)) (hg : Continuous (g · z)) :
    (∫ θ, ⟪f θ z, polarMean g z⟫_ℝ ∂angleHaar) =
      ∫ θ, ⟪polarMean f z, g θ z⟫_ℝ ∂angleHaar := by
  have hf₀ : polarMean f z 1 = 0 := by simp [polarMean_components hf]
  have hg₀ : polarMean g z 1 = 0 := by simp [polarMean_components hg]
  calc
    _ = ∫ θ, ⟪polarMean g z, f θ z⟫_ℝ ∂angleHaar :=
      integral_congr_ae (Eventually.of_forall fun _ => real_inner_comm _ _)
    _ = ⟪polarMean g z, polarMean f z⟫_ℝ := (integral_inner_polarMean_eq hf hg₀).symm
    _ = ⟪polarMean f z, polarMean g z⟫_ℝ := real_inner_comm _ _
    _ = _ := integral_inner_polarMean_eq hg hf₀

theorem wallPoint_rotation (h : ℝ → ℝ) (θ φ : Real.Angle) (z : ℝ) :
    rotation φ (wallPoint h θ z) = wallPoint h (φ + θ) z := by
  rw [wallPoint, wallPoint, rotation_add]

theorem wallPoint_reflection (h : ℝ → ℝ) (θ : Real.Angle) (z : ℝ) :
    reflection (wallPoint h θ z) = wallPoint h (-θ) z := by
  have hFix : reflection (meridianPoint (h z) z) = meridianPoint (h z) z := by
    simp [reflection_apply, meridianPoint]
  rw [wallPoint, wallPoint, reflection_rotation, hFix]

private theorem continuous_polarPullback {h : ℝ → ℝ} {g : Cartesian → Cartesian} {z : ℝ}
    (hG : Continuous (fun θ => g (wallPoint h θ z))) : Continuous (fun θ => polarPullback h g θ z) :=
  continuous_rotation_uncurry.comp (continuous_neg.prodMk hG)

/-- The orthogonal mean of the Cartesian wall field, with each test transformed back. -/
def wallOrbitMean (h : ℝ → ℝ) (g : Cartesian → Cartesian) (θ : Real.Angle) (z : ℝ) : Cartesian :=
  ∫ φ, (1 / 2 : ℝ) • (rotation (-φ) (g (rotation φ (wallPoint h θ z))) +
    reflection (rotation (-φ) (g (rotation φ (reflection (wallPoint h θ z)))))) ∂angleHaar

theorem wallOrbitMean_eq {h : ℝ → ℝ} {g : Cartesian → Cartesian} {z : ℝ} (θ : Real.Angle)
    (hG : Continuous (fun φ => g (wallPoint h φ z))) :
    wallOrbitMean h g θ z = rotation θ (polarMean (polarPullback h g) z) := by
  rw [← integral_orthogonal_orbit_eq_polarMean (continuous_polarPullback hG) θ]
  let F (φ : Real.Angle) : Cartesian := (1 / 2 : ℝ) •
    (polarPullback h g (φ + θ) z + reflection (polarPullback h g (φ - θ) z))
  have hInt : rotation θ (∫ φ, F φ ∂angleHaar) = ∫ φ, rotation θ (F φ) ∂angleHaar :=
    ((rotation θ).toLinearIsometry.integral_comp_comm (μ := angleHaar) F).symm
  change wallOrbitMean h g θ z = rotation θ (∫ φ, F φ ∂angleHaar)
  rw [hInt]
  unfold wallOrbitMean
  apply integral_congr_ae
  apply Eventually.of_forall
  intro φ
  dsimp only [F]
  rw [map_smul, map_add, wallPoint_rotation, wallPoint_reflection, wallPoint_rotation, ← sub_eq_add_neg]
  unfold polarPullback
  have hPlus (v : Cartesian) : rotation θ (rotation (-(φ + θ)) v) = rotation (-φ) v := by
    rw [← rotation_add, show θ + -(φ + θ) = -φ by abel]
  have hMinus (v : Cartesian) :
      rotation θ (reflection (rotation (-(φ - θ)) v)) = reflection (rotation (-φ) v) := by
    have hFlip (w : Cartesian) : rotation θ (reflection w) = reflection (rotation (-θ) w) := by
      rw [reflection_rotation, neg_neg]
    rw [hFlip, ← rotation_add, show -θ + -(φ - θ) = -φ by abel]
  rw [hPlus, hMinus]

private theorem rotation_polarPullback (h : ℝ → ℝ) (u : Cartesian → Cartesian) (θ : Real.Angle) (z : ℝ) :
    rotation θ (polarPullback h u θ z) = u (wallPoint h θ z) := by
  rw [polarPullback, ← rotation_add, add_neg_cancel, rotation_zero]

/-- For arbitrary lateral tests the averaged traction pairs as the original traction against the averaged test. -/
theorem integral_wallOrbitMean_adjoint {h : ℝ → ℝ} {v g : Cartesian → Cartesian} {z : ℝ}
    (hV : Continuous (fun θ => v (wallPoint h θ z))) (hG : Continuous (fun θ => g (wallPoint h θ z))) :
    (∫ θ, ⟪v (wallPoint h θ z), wallOrbitMean h g θ z⟫_ℝ ∂angleHaar) =
      ∫ θ, ⟪wallOrbitMean h v θ z, g (wallPoint h θ z)⟫_ℝ ∂angleHaar := by
  calc
    _ = ∫ θ, ⟪polarPullback h v θ z, polarMean (polarPullback h g) z⟫_ℝ ∂angleHaar := by
      apply integral_congr_ae
      exact Eventually.of_forall fun θ => by
        change ⟪v (wallPoint h θ z), wallOrbitMean h g θ z⟫_ℝ =
          ⟪polarPullback h v θ z, polarMean (polarPullback h g) z⟫_ℝ
        rw [wallOrbitMean_eq θ hG, ← rotation_polarPullback h v θ z, (rotation θ).inner_map_map]
    _ = ∫ θ, ⟪polarMean (polarPullback h v) z, polarPullback h g θ z⟫_ℝ ∂angleHaar :=
      integral_polarMean_adjoint (continuous_polarPullback hV) (continuous_polarPullback hG)
    _ = _ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun θ => by
        change ⟪polarMean (polarPullback h v) z, polarPullback h g θ z⟫_ℝ =
          ⟪wallOrbitMean h v θ z, g (wallPoint h θ z)⟫_ℝ
        rw [wallOrbitMean_eq θ hV, ← rotation_polarPullback h g θ z, (rotation θ).inner_map_map]

private theorem wallTest_eq_rotation {h : ℝ → ℝ} {v : Cartesian → Cartesian} {S : Set Cartesian}
    {z : ℝ} (hV : CartesianAxisymmetricOn S v) (hMem : meridianPoint (h z) z ∈ S) (θ : Real.Angle) :
    v (wallPoint h θ z) = rotation θ (v (meridianPoint (h z) z)) := by
  induction θ using Real.Angle.induction_on with
  | h θ => simpa only [wallPoint, rotation_real] using hV _ hMem θ

private theorem test_meridian_swirlFree {h : ℝ → ℝ} {v : Cartesian → Cartesian} {z : ℝ}
    (hh : 0 < h z) (hAz :
      -(meridianPoint (h z) z 1) * v (meridianPoint (h z) z) 0 +
        meridianPoint (h z) z 0 * v (meridianPoint (h z) z) 1 = 0) :
    v (meridianPoint (h z) z) 1 = 0 := by
  have hz : h z * v (meridianPoint (h z) z) 1 = 0 := by
    simpa only [meridianPoint, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      neg_zero, zero_mul, zero_add] using hAz
  exact (mul_eq_zero.mp hz).resolve_left hh.ne'

/-- The averaged lateral traction has the same weak pairing on an axisymmetric swirl-free test. -/
theorem integral_wallOrbitMean_inner_eq {h : ℝ → ℝ} {v g : Cartesian → Cartesian} {S : Set Cartesian}
    {z : ℝ} (hh : 0 < h z) (hG : Continuous (fun φ => g (wallPoint h φ z)))
    (hV : CartesianAxisymmetricOn S v) (hMem : meridianPoint (h z) z ∈ S)
    (hAz : -(meridianPoint (h z) z 1) * v (meridianPoint (h z) z) 0 +
      meridianPoint (h z) z 0 * v (meridianPoint (h z) z) 1 = 0) :
    (∫ θ, ⟪v (wallPoint h θ z), wallOrbitMean h g θ z⟫_ℝ ∂angleHaar) =
      ∫ θ, ⟪v (wallPoint h θ z), g (wallPoint h θ z)⟫_ℝ ∂angleHaar := by
  let w := v (meridianPoint (h z) z)
  have hw : w 1 = 0 := test_meridian_swirlFree hh hAz
  have hOrig (θ : Real.Angle) : ⟪v (wallPoint h θ z), g (wallPoint h θ z)⟫_ℝ =
      ⟪w, polarPullback h g θ z⟫_ℝ := by
    rw [wallTest_eq_rotation hV hMem, polarPullback]
    have h := (rotation θ).inner_map_map w (rotation (-θ) (g (wallPoint h θ z)))
    rwa [← rotation_add, add_neg_cancel, rotation_zero] at h
  have hMean (θ : Real.Angle) : ⟪v (wallPoint h θ z), wallOrbitMean h g θ z⟫_ℝ =
      ⟪w, polarMean (polarPullback h g) z⟫_ℝ := by
    rw [wallTest_eq_rotation hV hMem, wallOrbitMean_eq θ hG]
    exact (rotation θ).inner_map_map _ _
  simp_rw [hOrig, hMean]
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_inner_polarMean_eq (continuous_polarPullback hG) hw

/-- The same pairing identity after integration against the axial surface density. -/
theorem integral_weighted_wallOrbitMean_inner_eq {h density : ℝ → ℝ}
    {v g : Cartesian → Cartesian} {S : Set Cartesian} {I : Set ℝ} (hI : MeasurableSet I)
    (hh : ∀ z ∈ I, 0 < h z) (hG : ∀ z ∈ I, Continuous (fun φ => g (wallPoint h φ z)))
    (hV : CartesianAxisymmetricOn S v) (hMem : ∀ z ∈ I, meridianPoint (h z) z ∈ S)
    (hAz : ∀ z ∈ I, -(meridianPoint (h z) z 1) * v (meridianPoint (h z) z) 0 +
      meridianPoint (h z) z 0 * v (meridianPoint (h z) z) 1 = 0) :
    (∫ z in I, density z * (∫ θ, ⟪v (wallPoint h θ z), wallOrbitMean h g θ z⟫_ℝ ∂angleHaar)) =
      ∫ z in I, density z * (∫ θ, ⟪v (wallPoint h θ z), g (wallPoint h θ z)⟫_ℝ ∂angleHaar) := by
  apply setIntegral_congr_fun hI
  intro z hz
  exact congrArg (density z * ·)
    (integral_wallOrbitMean_inner_eq (hh z hz) (hG z hz) hV (hMem z hz) (hAz z hz))

end

end DropFormation.Manuscript.AppB.Lemma01PolarAverage
