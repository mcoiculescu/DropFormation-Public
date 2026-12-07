import DropFormation.Manuscript.AppA.Lemma02Korn
import DropFormation.Manuscript.AppA.Lemma03LocalMollify
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# The distributional strain identity in Lemma A.2

Testing the weak first derivatives against derivatives of smooth compactly
supported functions gives the commutation identity. Taking the indicated
linear combination gives the derivative of a gradient entry in terms of
derivatives of the strain entries.
-/

open ContinuousLinearMap Filter MeasureTheory Set
open scoped ContDiff

namespace DropFormation.Manuscript.AppA.Lemma02WeakIdentity

open Lemma03LocalMollify

/-- Directional derivative along a Cartesian coordinate axis. -/
noncomputable def testPartial (j : Fin 3) (φ : Cartesian → ℝ) (x : Cartesian) : ℝ :=
  fderiv ℝ φ x (EuclideanSpace.single j 1)

theorem contDiff_partial {φ : Cartesian → ℝ} (hφ : ContDiff ℝ ∞ φ) (j : Fin 3) :
    ContDiff ℝ ∞ (testPartial j φ) := (hφ.fderiv_right (by simp)).clm_apply contDiff_const

theorem hasCompactSupport_partial {φ : Cartesian → ℝ} (hφ : HasCompactSupport φ) (j : Fin 3) :
    HasCompactSupport (testPartial j φ) := hφ.fderiv_apply ℝ _

theorem tsupport_partial_subset (φ : Cartesian → ℝ) (j : Fin 3) :
    tsupport (testPartial j φ) ⊆ tsupport φ := tsupport_fderiv_apply_subset ℝ _

/-- Scalar coordinate pairing of the weak derivative. -/
theorem weakDerivative_coordinate {Ω : Set Cartesian} {v : Cartesian → Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω v A) (hv : MemLp v 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω)) {φ : Cartesian → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω)
    (i j : Fin 3) :
    (∫ x in Ω, testPartial j φ x * v x i) = -(∫ x in Ω, φ x * A x (EuclideanSpace.single j 1) i) := by
  let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj i
  let e : Cartesian := EuclideanSpace.single j 1
  have hd : MemLp (testPartial j φ) 2 (volume.restrict Ω) :=
    (contDiff_partial hφ j).continuous.memLp_of_hasCompactSupport (hasCompactSupport_partial hφc j)
  have htest : MemLp φ 2 (volume.restrict Ω) := hφ.continuous.memLp_of_hasCompactSupport hφc
  have hdir : MemLp (fun x => A x e) 2 (volume.restrict Ω) :=
    (ContinuousLinearMap.apply ℝ Cartesian e).comp_memLp' hA
  have hL : Integrable (fun x => testPartial j φ x • v x) (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (hv.smul hd)
  have hR : Integrable (fun x => φ x • A x e) (volume.restrict Ω) :=
    memLp_one_iff_integrable.mp (hdir.smul htest)
  have h := congrArg P (hWeak e φ hφ hφc hφΩ)
  change P (∫ x in Ω, testPartial j φ x • v x) = P (-(∫ x in Ω, φ x • A x e)) at h
  rw [← P.integral_comp_comm hL, map_neg, ← P.integral_comp_comm hR] at h
  simp only [map_smul, smul_eq_mul] at h
  exact h

private theorem partial_partial_eq {φ : Cartesian → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (x : Cartesian) (j l : Fin 3) : testPartial j (testPartial l φ) x = testPartial l (testPartial j φ) x := by
  have hSmooth : ContDiff ℝ 1 (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hD : DifferentiableAt ℝ (fderiv ℝ φ) x := hSmooth.differentiable (by simp) x
  have hEntry (a b : Fin 3) : testPartial a (testPartial b φ) x =
      fderiv ℝ (fderiv ℝ φ) x (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) := by
    let P := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single b (1 : ℝ))
    have hD' := P.hasFDerivAt.comp x hD.hasFDerivAt
    exact congrArg (fun L : Cartesian →L[ℝ] ℝ => L (EuclideanSpace.single a 1)) hD'.fderiv
  rw [hEntry j l, hEntry l j]
  exact (hφ.contDiffAt.isSymmSndFDerivAt (by simp)).eq _ _

private theorem weakDerivative_mixed_pairing {Ω : Set Cartesian} {v : Cartesian → Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω v A) (hv : MemLp v 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω)) {φ : Cartesian → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω)
    (i j l : Fin 3) :
    (∫ x in Ω, testPartial l φ x * A x (EuclideanSpace.single j 1) i) =
      ∫ x in Ω, testPartial j φ x * A x (EuclideanSpace.single l 1) i := by
  have hj := weakDerivative_coordinate hWeak hv hA (contDiff_partial hφ l)
    (hasCompactSupport_partial hφc l) ((tsupport_partial_subset φ l).trans hφΩ) i j
  have hl := weakDerivative_coordinate hWeak hv hA (contDiff_partial hφ j)
    (hasCompactSupport_partial hφc j) ((tsupport_partial_subset φ j).trans hφΩ) i l
  have hComm : testPartial j (testPartial l φ) = testPartial l (testPartial j φ) :=
    funext fun x => partial_partial_eq hφ x j l
  rw [hComm] at hj
  exact neg_injective (hj.symm.trans hl)

/-- The identity `∂ₗ ∂ⱼ vᵢ = ∂ₗ Dᵢⱼ + ∂ⱼ Dᵢₗ - ∂ᵢ Dⱼₗ` against smooth compactly supported
tests, where `D` is the strain of the weak first derivative `A`. -/
theorem weakDerivative_strain_identity {Ω : Set Cartesian} {v : Cartesian → Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hWeak : WeakDerivative volume Ω v A) (hv : MemLp v 2 (volume.restrict Ω))
    (hA : MemLp A 2 (volume.restrict Ω)) {φ : Cartesian → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) (hφΩ : tsupport φ ⊆ Ω)
    (i j l : Fin 3) :
    (∫ x in Ω, testPartial l φ x * A x (EuclideanSpace.single j 1) i) =
      (∫ x in Ω, testPartial l φ x * strain (A x) (EuclideanSpace.single j 1) i) +
      (∫ x in Ω, testPartial j φ x * strain (A x) (EuclideanSpace.single l 1) i) -
      (∫ x in Ω, testPartial i φ x * strain (A x) (EuclideanSpace.single l 1) j) := by
  let e := fun k : Fin 3 => EuclideanSpace.single k (1 : ℝ)
  have hI (a b c : Fin 3) : Integrable (fun x => testPartial c φ x * A x (e b) a)
      (volume.restrict Ω) := by
    have hφc' : MemLp (testPartial c φ) 2 (volume.restrict Ω) :=
      (contDiff_partial hφ c).continuous.memLp_of_hasCompactSupport (hasCompactSupport_partial hφc c)
    have hAb : MemLp (fun x => A x (e b) a) 2 (volume.restrict Ω) :=
      ((EuclideanSpace.proj a).comp (ContinuousLinearMap.apply ℝ Cartesian (e b))).comp_memLp' hA
    exact hφc'.integrable_mul hAb
  have hExpand (a b c : Fin 3) :
      (∫ x in Ω, testPartial c φ x * strain (A x) (e b) a) =
        ((∫ x in Ω, testPartial c φ x * A x (e b) a) +
          ∫ x in Ω, testPartial c φ x * A x (e a) b) / 2 := by
    have hs (x : Cartesian) : strain (A x) (e b) a =
        (A x (e b) a + A x (e a) b) / 2 := Lemma02Korn.strain_entry (A x) a b
    calc
      _ = ∫ x in Ω, (testPartial c φ x * A x (e b) a +
          testPartial c φ x * A x (e a) b) / 2 := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        change testPartial c φ x * strain (A x) (e b) a =
          (testPartial c φ x * A x (e b) a + testPartial c φ x * A x (e a) b) / 2
        rw [hs x, mul_div_assoc', mul_add]
      _ = _ := by rw [integral_div, integral_add (hI a b c) (hI b a c)]
  rw [hExpand i j l, hExpand i l j, hExpand j l i]
  have hComm := weakDerivative_mixed_pairing hWeak hv hA hφ hφc hφΩ
  linarith only [hComm i j l, hComm j i l, hComm l i j]

end DropFormation.Manuscript.AppA.Lemma02WeakIdentity
