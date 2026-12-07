import DropFormation.Manuscript.AppA.Lemma05NormalShear
import DropFormation.Manuscript.AppB.Lemma01SideChart
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Flattening the positive side chart of the slab

The change of Cartesian coordinates sends the second and axial coordinates
to the base of the graph and the negative first coordinate to its height.
The graph shear then puts the fluid above the flat boundary.
-/

namespace DropFormation.Manuscript.AppB.Lemma01SideFlattening

open Set ScreenedPressureSlab Lemma01SideChart AppA.Lemma05NormalShear
open scoped ContDiff

noncomputable section

private def sideCoordinateMap (x : Cartesian) : Cartesian := WithLp.toLp 2 ![x 1, x 2, -x 0]

private def sideCoordinateInverse (q : Cartesian) : Cartesian := WithLp.toLp 2 ![-q 2, q 0, q 1]

/-- Cartesian coordinates adapted to the positive side of the slab. -/
def sideCoordinates : Cartesian ≃ₗᵢ[ℝ] Cartesian where
  toLinearEquiv :=
    { toFun := sideCoordinateMap
      invFun := sideCoordinateInverse
      left_inv := fun x => by
        ext i
        fin_cases i <;> simp [sideCoordinateMap, sideCoordinateInverse]
      right_inv := fun q => by
        ext i
        fin_cases i <;> simp [sideCoordinateMap, sideCoordinateInverse]
      map_add' := fun x y => by
        ext i
        fin_cases i <;> simp [sideCoordinateMap, PiLp.add_apply, add_comm]
      map_smul' := fun c x => by
        ext i
        fin_cases i <;> simp [sideCoordinateMap, PiLp.smul_apply, smul_eq_mul, mul_neg] }
  norm_map' := fun x => by
    change ‖sideCoordinateMap x‖ = ‖x‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    (simp [sideCoordinateMap, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]; ring)

@[simp] theorem sideCoordinates_apply_zero (x : Cartesian) : sideCoordinates x 0 = x 1 := rfl

@[simp] theorem sideCoordinates_apply_one (x : Cartesian) : sideCoordinates x 1 = x 2 := rfl

@[simp] theorem sideCoordinates_apply_two (x : Cartesian) : sideCoordinates x 2 = -x 0 := rfl

@[simp] theorem sideCoordinates_symm_apply_zero (q : Cartesian) : sideCoordinates.symm q 0 = -q 2 := rfl

@[simp] theorem sideCoordinates_symm_apply_one (q : Cartesian) : sideCoordinates.symm q 1 = q 0 := rfl

@[simp] theorem sideCoordinates_symm_apply_two (q : Cartesian) : sideCoordinates.symm q 2 = q 1 := rfl

/-- The height function in the Cartesian coordinates of the graph shear. -/
def sideHeight (h : ℝ → ℝ) (b : Transverse) : ℝ := -sideGraph h (b 0) (b 1)

/-- The side-wall flattening, with its third coordinate increasing into the fluid. -/
def flattenSide (h : ℝ → ℝ) (x : Cartesian) : Cartesian :=
  unshear (sideHeight h) (sideCoordinates x)

/-- The inverse chart from the flattened coordinates to the physical slab. -/
def unflattenSide (h : ℝ → ℝ) (q : Cartesian) : Cartesian :=
  sideCoordinates.symm (shear (sideHeight h) q)

@[simp] theorem unflattenSide_flattenSide (h : ℝ → ℝ) (x : Cartesian) :
    unflattenSide h (flattenSide h x) = x := by
  simp [unflattenSide, flattenSide]

@[simp] theorem flattenSide_unflattenSide (h : ℝ → ℝ) (q : Cartesian) :
    flattenSide h (unflattenSide h q) = q := by
  simp [unflattenSide, flattenSide]

@[simp] theorem flattenSide_apply_zero (h : ℝ → ℝ) (x : Cartesian) : flattenSide h x 0 = x 1 := by
  simp [flattenSide, unshear, axis, PiLp.sub_apply, PiLp.smul_apply]

@[simp] theorem flattenSide_apply_one (h : ℝ → ℝ) (x : Cartesian) : flattenSide h x 1 = x 2 := by
  simp [flattenSide, unshear, axis, PiLp.sub_apply, PiLp.smul_apply]

@[simp] theorem flattenSide_apply_two (h : ℝ → ℝ) (x : Cartesian) :
    flattenSide h x 2 = sideGraph h (x 1) (x 2) - x 0 := by
  (simp [flattenSide, unshear, sideHeight, axis, PiLp.smul_apply]; ring)

@[simp] theorem unflattenSide_apply_zero (h : ℝ → ℝ) (q : Cartesian) :
    unflattenSide h q 0 = sideGraph h (q 0) (q 1) - q 2 := by
  simp [unflattenSide, shear, sideHeight, axis, PiLp.add_apply, PiLp.smul_apply]
  ring

@[simp] theorem unflattenSide_apply_one (h : ℝ → ℝ) (q : Cartesian) : unflattenSide h q 1 = q 0 := by
  simp [unflattenSide, shear, axis, PiLp.add_apply, PiLp.smul_apply]

@[simp] theorem unflattenSide_apply_two (h : ℝ → ℝ) (q : Cartesian) : unflattenSide h q 2 = q 1 := by
  simp [unflattenSide, shear, axis, PiLp.add_apply, PiLp.smul_apply]

def flattenedSidePatch (h : ℝ → ℝ) : Set Cartesian :=
  {q | q 2 < sideGraph h (q 0) (q 1) ∧ |q 0| ≤ 1 / 4 ∧ |q 1| < 1}

theorem unflattenSide_mem_positiveSidePatch {h : ℝ → ℝ} {q : Cartesian} :
    unflattenSide h q ∈ positiveSidePatch ↔ q ∈ flattenedSidePatch h := by
  simp [positiveSidePatch, flattenedSidePatch, sub_pos]

/-- The open fluid in the side patch maps to the positive third coordinate. -/
theorem mem_unitSlab_iff_flattenSide_pos {h : ℝ → ℝ} {x : Cartesian}
    (hh : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) (hx : x ∈ positiveSidePatch) :
    x ∈ unitSlab h 1 ↔ 0 < flattenSide h x 2 := by
  simpa only [flattenSide_apply_two, sub_pos] using mem_unitSlab_iff_lt_sideGraph hh hx

/-- The physical lateral wall in the side patch maps to the flat boundary. -/
theorem transverse_norm_eq_radius_iff_flattenSide_eq_zero {h : ℝ → ℝ} {x : Cartesian}
    (hh : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) (hx : x ∈ positiveSidePatch) :
    ‖transversePart x‖ = h (x 2) ↔ flattenSide h x 2 = 0 := by
  rw [transverse_norm_eq_radius_iff_eq_sideGraph hh hx, flattenSide_apply_two, sub_eq_zero]
  exact eq_comm

theorem image_sidePatch_inter_unitSlab {h : ℝ → ℝ}
    (hh : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z) :
    flattenSide h '' (positiveSidePatch ∩ unitSlab h 1) =
      flattenedSidePatch h ∩ {q | 0 < q 2} := by
  ext q
  constructor
  · rintro ⟨x, ⟨hPatch, hSlab⟩, rfl⟩
    refine ⟨unflattenSide_mem_positiveSidePatch.mp ?_, (mem_unitSlab_iff_flattenSide_pos hh hPatch).mp hSlab⟩
    simpa only [unflattenSide_flattenSide] using hPatch
  · rintro ⟨hPatch, hIn⟩
    have hx := unflattenSide_mem_positiveSidePatch.mpr hPatch
    refine ⟨unflattenSide h q, ⟨hx, (mem_unitSlab_iff_flattenSide_pos hh hx).mpr ?_⟩,
      flattenSide_unflattenSide h q⟩
    change 0 < q 2 at hIn
    simpa only [flattenSide_unflattenSide] using hIn

theorem contDiffAt_sideHeight {n : ℕ∞} {h : ℝ → ℝ} {b : Transverse}
    (hh : ContDiffAt ℝ n h (b 1)) (hLower : (9 / 10 : ℝ) ≤ h (b 1)) (hy : |b 0| ≤ 1 / 4) :
    ContDiffAt ℝ n (sideHeight h) b := by
  let p₀ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hProjection : ContDiffAt ℝ n (fun p : Transverse => (p 0, p 1)) b :=
    (p₀.contDiff.prodMk p₁.contDiff).contDiffAt
  exact ((contDiffAt_sideGraph hh hLower hy).comp b hProjection).neg

theorem fderiv_sideHeight_apply {h : ℝ → ℝ} {b : Transverse}
    (hh : DifferentiableAt ℝ h (b 1)) (hRad : 0 < h (b 1) ^ 2 - b 0 ^ 2) (v : Transverse) :
    fderiv ℝ (sideHeight h) b v =
      (b 0 * v 0 - h (b 1) * deriv h (b 1) * v 1) / sideGraph h (b 0) (b 1) := by
  let p₀ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p₁ : Transverse →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hHeight : HasFDerivAt (fun p : Transverse => h (p 1)) (deriv h (b 1) • p₁) b :=
    hh.hasDerivAt.comp_hasFDerivAt b p₁.hasFDerivAt
  have hTransverse : HasFDerivAt (fun p : Transverse => p 0) p₀ b := p₀.hasFDerivAt
  have hD := (hHeight.pow 2).sub (hTransverse.pow 2)
  have hMap : fderiv ℝ (sideHeight h) b =
      -((1 / (2 * sideGraph h (b 0) (b 1))) •
        ((2 * h (b 1)) • (deriv h (b 1) • p₁) - (2 * b 0) • p₀)) := by
    have hMapRaw := (hD.sqrt hRad.ne').neg.fderiv
    change fderiv ℝ (fun p : Transverse => -Real.sqrt (h (p 1) ^ 2 - p 0 ^ 2)) b = _
    have hFun : (fun p : Transverse => -Real.sqrt (h (p 1) ^ 2 - p 0 ^ 2)) =
        fun p : Transverse => -Real.sqrt (((fun p : Transverse => h (p 1) ^ 2) - fun p : Transverse => p 0 ^ 2) p) := rfl
    rw [hFun]
    refine hMapRaw.trans ?_
    simp only [Nat.reduceSub, pow_one, two_nsmul, two_mul, Pi.sub_apply]
    rfl
  rw [hMap]
  simp only [_root_.neg_apply, _root_.smul_apply, _root_.sub_apply, smul_eq_mul]
  change -(1 / (2 * sideGraph h (b 0) (b 1)) *
      (2 * h (b 1) * (deriv h (b 1) * v 1) - 2 * b 0 * v 0)) = _
  have hGraph : sideGraph h (b 0) (b 1) ≠ 0 := (Real.sqrt_pos.mpr hRad).ne'
  field_simp [hGraph]; ring

/-- The A.5 graph normal is the inward, unnormalized physical normal in
the adapted Cartesian coordinates. -/
theorem normal_sideHeight_eq_inward {h : ℝ → ℝ} {q : Cartesian}
    (hh : DifferentiableAt ℝ h (q 1)) (hRad : 0 < h (q 1) ^ 2 - q 0 ^ 2) :
    normal (sideHeight h) q = sideCoordinates (WithLp.toLp 2 ![
      -1, -q 0 / sideGraph h (q 0) (q 1), h (q 1) * deriv h (q 1) / sideGraph h (q 0) (q 1)]) := by
  have hh' : DifferentiableAt ℝ h (horizontal q 1) := hh
  have hRad' : 0 < h (horizontal q 1) ^ 2 - horizontal q 0 ^ 2 := hRad
  have h₀ : AppA.Lemma05NormalShear.slope (sideHeight h) 0 q = q 0 / sideGraph h (q 0) (q 1) := by
    unfold AppA.Lemma05NormalShear.slope
    rw [fderiv_sideHeight_apply hh' hRad']
    simp [axis]
  have h₁ : AppA.Lemma05NormalShear.slope (sideHeight h) 1 q =
      -(h (q 1) * deriv h (q 1) / sideGraph h (q 0) (q 1)) := by
    unfold AppA.Lemma05NormalShear.slope
    rw [fderiv_sideHeight_apply hh' hRad']
    simp [axis, neg_div]
  obtain ⟨hn₀, hn₁, hn₂⟩ := normal_coordinates (sideHeight h) q
  ext i
  fin_cases i <;> simp [hn₀, hn₁, hn₂, h₀, h₁, neg_div]

/-- The rotated outward unit normal is a negative multiple of the A.5
graph normal. -/
theorem sideCoordinates_outwardNormal_eq {L : ℝ} {h : AddCircle L → ℝ} {q : Cartesian}
    (hh : DifferentiableAt ℝ (liftCircle L h) (q 1)) (hPos : 0 < liftCircle L h (q 1))
    (hRad : 0 < liftCircle L h (q 1) ^ 2 - q 0 ^ 2) :
    let g := sideGraph (liftCircle L h) (q 0) (q 1)
    sideCoordinates (outwardNormal h (WithLp.toLp 2 ![g, q 0]) (q 1)) =
      (-(g / (liftCircle L h (q 1) * Real.sqrt (1 + deriv (liftCircle L h) (q 1) ^ 2)))) •
        normal (sideHeight (liftCircle L h)) q := by
  dsimp only
  rw [normal_sideHeight_eq_inward hh hRad]
  have hG : sideGraph (liftCircle L h) (q 0) (q 1) ≠ 0 := (Real.sqrt_pos.mpr hRad).ne'
  have hS : Real.sqrt (1 + deriv (liftCircle L h) (q 1) ^ 2) ≠ 0 :=
    (Real.sqrt_pos.mpr (by positivity)).ne'
  ext i
  fin_cases i <;> simp [outwardNormal, PiLp.smul_apply, smul_eq_mul] <;>
    field_simp [hPos.ne', hG, hS]

end

end DropFormation.Manuscript.AppB.Lemma01SideFlattening
