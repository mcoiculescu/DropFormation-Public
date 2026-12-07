import DropFormation.Manuscript.AppA.Lemma01TruncatedKernel

/-!
# The truncated vector field in Lemma A.1

The $i$th component is the difference of the two scalar terms with data
$(q,z_i\omega)$ and $(y_iq,\omega)$. Both terms have support in the same
compact segment set.
-/

namespace DropFormation.Manuscript.AppA.Lemma01TruncatedVector

open Function MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01DivergenceIdentity
open DropFormation.Manuscript.AppA.Lemma01TruncatedKernel

noncomputable section

/-- Multiplication by a Cartesian coordinate. -/
def coordinateProduct (q : Cartesian → ℝ) (i : Fin 3) (x : Cartesian) : ℝ :=
  x i * q x

private theorem tsupport_coordinateProduct_subset (q : Cartesian → ℝ) (i : Fin 3) :
    tsupport (coordinateProduct q i) ⊆ tsupport q := by
  apply closure_mono
  intro x hx
  by_contra h
  apply hx
  exact mul_eq_zero.mpr (Or.inr (Function.notMem_support.mp h))

private theorem compactSupport_coordinateProduct {q : Cartesian → ℝ}
    (hq : HasCompactSupport q) (i : Fin 3) : HasCompactSupport (coordinateProduct q i) :=
  hq.of_isClosed_subset isClosed_closure (tsupport_coordinateProduct_subset q i)

private theorem contDiff_coordinateProduct {q : Cartesian → ℝ} (hq : ContDiff ℝ 1 q)
    (i : Fin 3) : ContDiff ℝ 1 (coordinateProduct q i) :=
  (EuclideanSpace.proj i).contDiff.mul hq

/-- The actual spatial vector field associated with the truncated segment integral. -/
def truncatedBogovskii (S : Set ℝ) (q ω : Cartesian → ℝ) (x : Cartesian) : Cartesian :=
  WithLp.toLp 2 fun i : Fin 3 ↦ truncatedComponent S q (coordinateProduct ω i) x -
    truncatedComponent S (coordinateProduct q i) ω x

@[simp] theorem truncatedBogovskii_apply (S : Set ℝ) (q ω : Cartesian → ℝ)
    (x : Cartesian) (i : Fin 3) :
    truncatedBogovskii S q ω x i =
      truncatedComponent S q (coordinateProduct ω i) x -
        truncatedComponent S (coordinateProduct q i) ω x := rfl

private theorem segmentSupport_mono {g₁ g₂ φ₁ φ₂ : Cartesian → ℝ}
    (hg : tsupport g₁ ⊆ tsupport g₂) (hφ : tsupport φ₁ ⊆ tsupport φ₂) :
    segmentSupport g₁ φ₁ ⊆ segmentSupport g₂ φ₂ := by
  rintro x ⟨p, hp, rfl⟩
  exact ⟨p, ⟨hp.1, hφ hp.2.1, hg hp.2.2⟩, rfl⟩

theorem tsupport_truncatedBogovskii_subset {S : Set ℝ} (hS : MeasurableSet S)
    (hST : S ⊆ Icc (0 : ℝ) 1) (hSpos : S ⊆ Ioi (0 : ℝ))
    {q ω : Cartesian → ℝ} (hq : HasCompactSupport q) (hω : HasCompactSupport ω) :
    tsupport (truncatedBogovskii S q ω) ⊆ segmentSupport q ω := by
  apply closure_minimal _ (isCompact_segmentSupport hq hω).isClosed
  intro x hx
  by_contra hNot
  apply hx
  ext i
  have h₁ : truncatedComponent S q (coordinateProduct ω i) x = 0 := by
    apply Function.notMem_support.mp
    intro h
    exact hNot (segmentSupport_mono (Subset.rfl) (tsupport_coordinateProduct_subset ω i)
      (tsupport_truncatedComponent_subset hS hST hSpos hq (compactSupport_coordinateProduct hω i)
        (subset_tsupport _ h)))
  have h₂ : truncatedComponent S (coordinateProduct q i) ω x = 0 := by
    apply Function.notMem_support.mp
    intro h
    exact hNot (segmentSupport_mono (tsupport_coordinateProduct_subset q i) (Subset.rfl)
      (tsupport_truncatedComponent_subset hS hST hSpos (compactSupport_coordinateProduct hq i) hω
        (subset_tsupport _ h)))
  simp only [truncatedBogovskii_apply, h₁, h₂, sub_zero, PiLp.zero_apply]

theorem contDiff_truncatedBogovskii {S : Set ℝ} (hS : MeasurableSet S)
    (hSfin : (volume : Measure ℝ) S < ⊤) {a : ℝ} (ha : 0 < a)
    (hLower : ∀ t ∈ S, a ≤ t) {q ω : Cartesian → ℝ}
    (hq : ContDiff ℝ 1 q) (hω : ContDiff ℝ 1 ω) (hqK : HasCompactSupport q)
    (hωK : HasCompactSupport ω) : ContDiff ℝ 1 (truncatedBogovskii S q ω) := by
  have hCoordinates : ContDiff ℝ 1 (fun x (i : Fin 3) ↦
      truncatedComponent S q (coordinateProduct ω i) x -
        truncatedComponent S (coordinateProduct q i) ω x) := by
    apply contDiff_pi.mpr
    intro i
    have hqI : Integrable q volume := hq.continuous.integrable_of_hasCompactSupport hqK
    have hqMul := contDiff_coordinateProduct hq i
    have hqMulI : Integrable (coordinateProduct q i) volume :=
      hqMul.continuous.integrable_of_hasCompactSupport (compactSupport_coordinateProduct hqK i)
    exact ((contDiff_and_fderiv_truncatedComponent hS hSfin ha hLower hq.continuous.measurable
      hqI (contDiff_coordinateProduct hω i) (compactSupport_coordinateProduct hωK i)).1).sub
      (contDiff_and_fderiv_truncatedComponent hS hSfin ha hLower hqMul.continuous.measurable
        hqMulI hω hωK).1
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.contDiff.comp hCoordinates

end

end DropFormation.Manuscript.AppA.Lemma01TruncatedVector
