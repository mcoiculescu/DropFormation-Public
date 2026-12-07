import DropFormation.Definitions.AxisymmetricDivergence
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Strain derivatives and rigid motions in Lemma A.2

This file proves the strain derivative identity for classical fields, its
rigidity consequence on a connected open set, and the elimination of periodic
rigid motions in the axisymmetric swirl-free class. The weak Korn estimates
also need the bounded divergence inverse and compactness in Sobolev spaces.
-/

namespace DropFormation.Manuscript.AppA.Lemma02Korn

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

noncomputable section

private def e (i : Fin 3) : Cartesian := EuclideanSpace.single i 1

private def entry (i j : Fin 3) : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
  (EuclideanSpace.proj i).comp (ContinuousLinearMap.apply ℝ Cartesian (e j))

private theorem entry_apply (i j : Fin 3) (A : Cartesian →L[ℝ] Cartesian) :
    entry i j A = A (e j) i := rfl

/-- The coordinate entries of the strain are the symmetric part of the derivative. -/
theorem strain_entry (A : Cartesian →L[ℝ] Cartesian) (i j : Fin 3) :
    strain A (e j) i = (A (e j) i + A (e i) j) / 2 := by
  have hadj : A.adjoint (e j) i = A (e i) j := by
    simpa [e, EuclideanSpace.inner_single_left, EuclideanSpace.inner_single_right] using
      (ContinuousLinearMap.adjoint_inner_right A (e i) (e j))
  simp only [strain, smul_apply, add_apply, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, hadj]
  ring

private def strainEntry (i j : Fin 3) : (Cartesian →L[ℝ] Cartesian) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • (entry i j + entry j i)

private theorem strainEntry_apply (i j : Fin 3) (A : Cartesian →L[ℝ] Cartesian) :
    strainEntry i j A = strain A (e j) i := by
  rw [strain_entry]
  simp [strainEntry, entry_apply]
  ring

/-- The identity \(\partial_l\partial_j v_i
=\partial_lD_{ij}+\partial_jD_{il}-\partial_iD_{jl}\) in classical coordinates. -/
theorem secondDerivative_strain_identity {v : Cartesian → Cartesian} {x : Cartesian}
    (hv : ContDiffAt ℝ 2 v x) (i j l : Fin 3) :
    (fderiv ℝ (fderiv ℝ v) x (e l)) (e j) i =
      fderiv ℝ (fun y ↦ strain (fderiv ℝ v y) (e j) i) x (e l) +
      fderiv ℝ (fun y ↦ strain (fderiv ℝ v y) (e l) i) x (e j) -
      fderiv ℝ (fun y ↦ strain (fderiv ℝ v y) (e l) j) x (e i) := by
  have hD : DifferentiableAt ℝ (fderiv ℝ v) x :=
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt_one)
  have hsym := hv.isSymmSndFDerivAt (by simp)
  have herr (a b c : Fin 3) :
      fderiv ℝ (fun y ↦ strain (fderiv ℝ v y) (e b) a) x (e c) =
        ((fderiv ℝ (fderiv ℝ v) x (e c)) (e b) a +
          (fderiv ℝ (fderiv ℝ v) x (e c)) (e a) b) / 2 := by
    have hd := (strainEntry a b).hasFDerivAt.comp x hD.hasFDerivAt
    have h := congrArg (fun B : Cartesian →L[ℝ] ℝ ↦ B (e c)) hd.fderiv
    have hcomp : (fun y ↦ strain (fderiv ℝ v y) (e b) a) =
        (strainEntry a b) ∘ fderiv ℝ v := by
      funext y
      exact (strainEntry_apply a b (fderiv ℝ v y)).symm
    rw [hcomp]
    simpa only [ContinuousLinearMap.comp_apply, strainEntry_apply, strain_entry] using h
  rw [herr i j l, herr i l j, herr j l i]
  rw [hsym.eq (e j) (e l), hsym.eq (e i) (e l), hsym.eq (e i) (e j)]
  ring

private theorem clm_eq_zero_of_basis {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {A : Cartesian →L[ℝ] F} (h : ∀ i, A (e i) = 0) : A = 0 := by
  ext x
  have hx : (∑ i, x i • e i) = x := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, e] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr x
  rw [← hx, map_sum]
  simp [h]

/-- A twice differentiable field of vanishing strain on a connected open set
coincides there with a rigid motion. -/
theorem exists_rigid_of_strain_zero {v : Cartesian → Cartesian} {s : Set Cartesian}
    (ho : IsOpen s) (hc : IsPreconnected s) (hne : s.Nonempty)
    (hv : ContDiffOn ℝ 2 v s) (hzero : ∀ x ∈ s, strain (fderiv ℝ v x) = 0) :
    ∃ (A : Cartesian →L[ℝ] Cartesian) (b : Cartesian),
      strain A = 0 ∧ s.EqOn v (fun x ↦ A x + b) := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hc2 (x : Cartesian) (hx : x ∈ s) : ContDiffAt ℝ 2 v x :=
    hv.contDiffAt (ho.mem_nhds hx)
  have hd (x : Cartesian) (hx : x ∈ s) : DifferentiableAt ℝ (fderiv ℝ v) x :=
    ((hc2 x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt_one
  have hDzero (x : Cartesian) (hx : x ∈ s) : fderiv ℝ (fderiv ℝ v) x = 0 := by
    apply clm_eq_zero_of_basis
    intro l
    apply clm_eq_zero_of_basis
    intro j
    ext i
    have haux (a b : Fin 3) :
        fderiv ℝ (fun y ↦ strain (fderiv ℝ v y) (e b) a) x = 0 := by
      have hz : (fun y ↦ strain (fderiv ℝ v y) (e b) a) =ᶠ[𝓝 x] (fun _ ↦ 0) := by
        filter_upwards [ho.mem_nhds hx] with y hy using by simp [hzero y hy]
      rw [hz.fderiv_eq, fderiv_const_apply]
    rw [secondDerivative_strain_identity (hc2 x hx) i j l, haux, haux, haux]
    simp
  let A := fderiv ℝ v x₀
  have hA (x : Cartesian) (hx : x ∈ s) : fderiv ℝ v x = A :=
    ho.is_const_of_fderiv_eq_zero hc (fun x hx => (hd x hx).differentiableWithinAt)
      (fun x hx => hDzero x hx) hx hx₀
  obtain ⟨b, hb⟩ := ho.exists_eq_add_of_fderiv_eq hc
    (hv.differentiableOn (by norm_num)) A.differentiable.differentiableOn
    (fun x hx => (hA x hx).trans A.fderiv.symm)
  exact ⟨A, b, hzero x₀ hx₀, hb⟩

/-- Periodicity, axisymmetry and zero azimuthal velocity leave only an axial
translation among affine fields of zero strain. -/
theorem periodic_rigid_eq_axial {A : Cartesian →L[ℝ] Cartesian} {b : Cartesian}
    {s : Set Cartesian} {L r z : ℝ} (hL : L ≠ 0) (hr : r ≠ 0)
    (hstrain : strain A = 0) (hperiod : A (L • e 2) + b = A 0 + b)
    (haxis : CartesianAxisymmetricOn s (fun x ↦ A x + b))
    (haxisPoint : meridianPoint 0 z ∈ s)
    (hswirl : (A (meridianPoint r z) + b) 1 = 0) :
    A = 0 ∧ ∃ c : ℝ, b = c • e 2 := by
  have hAz : A (e 2) = 0 := by
    apply (smul_eq_zero.mp ?_).resolve_left hL
    have hp := add_right_cancel hperiod
    simpa only [map_smul, map_zero] using hp
  have hskew (i j : Fin 3) : A (e j) i + A (e i) j = 0 := by
    have he := strain_entry A i j
    rw [hstrain] at he
    simp only [zero_apply, PiLp.zero_apply] at he
    linarith
  have hpoint (t a : ℝ) : meridianPoint t a = t • e 0 + a • e 2 := by
    ext i
    fin_cases i <;> simp [meridianPoint, e]
  have hrot : rotateCartesian Real.pi (meridianPoint 0 z) = meridianPoint 0 z := by
    simp [rotateCartesian, meridianPoint]
  have hbfix := haxis _ haxisPoint Real.pi
  rw [hrot] at hbfix
  simp only [hpoint, zero_smul, zero_add, map_smul, hAz, smul_zero] at hbfix
  have hb0 : b 0 = 0 := by
    have h := congrArg (fun x : Cartesian ↦ x 0) hbfix
    simp [rotateCartesian] at h
    linarith
  have hb1 : b 1 = 0 := by
    have h := congrArg (fun x : Cartesian ↦ x 1) hbfix
    simp [rotateCartesian] at h
    linarith
  have hA01 : A (e 0) 1 = 0 := by
    have h := hswirl
    rw [hpoint, map_add, map_smul, map_smul, hAz, smul_zero, add_zero] at h
    simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hb1] at h
    exact h.resolve_left hr
  have hAall : ∀ i, A (e i) = 0 := by
    intro i
    ext j
    have hs := hskew j i
    fin_cases i <;> fin_cases j <;> simp [hAz, hA01] at hs ⊢ <;> try linarith
  refine ⟨clm_eq_zero_of_basis hAall, b 2, ?_⟩
  ext i
  fin_cases i <;> simp [e, hb0, hb1]

/-- The axial mean removes a constant axial translation on a domain of positive
finite volume. -/
theorem axial_translation_zero_of_axialIntegral_zero {s : Set Cartesian}
    {v : Cartesian → Cartesian} {c : ℝ}
    (hs : MeasurableSet s) (hvol : 0 < volume.real s)
    (hv : s.EqOn v (fun _ ↦ c • e 2)) (hmean : (∫ x in s, v x 2) = 0) :
    c = 0 := by
  have hInt : (∫ x in s, v x 2) = ∫ _ in s, c :=
    setIntegral_congr_fun hs fun x hx => by
      have heq := hv hx
      simp [heq, e, PiLp.smul_apply, smul_eq_mul]
  rw [hInt, setIntegral_const, smul_eq_mul] at hmean
  exact (mul_eq_zero.mp hmean).resolve_left hvol.ne'

/-- A positive continuous periodic tube has strictly positive finite volume in one period. -/
theorem fundamentalTube_measureReal_pos {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    0 < volume.real (fundamentalTube h) := by
  have hOne : IntegrableOn (fun _ : Cartesian ↦ (1 : ℝ)) (fundamentalTube h) := by
    simpa [liftField, e] using
      (axialIntegrable_of_continuous (u := fun _ : PeriodicSpace L ↦ e 2) hc
        continuous_const.continuousOn)
  have hfinite : volume (fundamentalTube h) < ⊤ :=
    ((integrableOn_const_iff (C := (1 : ℝ))).mp hOne).resolve_left (by simp)
  let openCut := liftedTube h ∩ (fun x : Cartesian ↦ x 2) ⁻¹' Ioo 0 L
  have hOpen : IsOpen openCut :=
    (isOpen_liftedTube hc).inter <| isOpen_Ioo.preimage (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2)
  have hL : 0 < L := Fact.out
  have hne : openCut.Nonempty := by
    refine ⟨meridianPoint 0 (L / 2), ?_, ?_⟩
    · change ‖(periodicProjection L (meridianPoint 0 (L / 2))).1‖ < liftCircle L h (L / 2)
      simpa only [norm_transverse_meridian, abs_zero, liftCircle] using
        hp ((L / 2 : ℝ) : AddCircle L)
    · change L / 2 ∈ Ioo 0 L
      exact ⟨by linarith, by linarith⟩
  have hsubset : openCut ⊆ fundamentalTube h := fun _ hx =>
    ⟨hx.1, hx.2.1.le, hx.2.2⟩
  have hpos : 0 < volume (fundamentalTube h) :=
    (hOpen.measure_pos volume hne).trans_le (measure_mono hsubset)
  exact ENNReal.toReal_pos hpos.ne' hfinite.ne

end

end DropFormation.Manuscript.AppA.Lemma02Korn
