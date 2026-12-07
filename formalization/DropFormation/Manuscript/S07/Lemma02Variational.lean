import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Tactic.Linarith

/-!
# The Hilbert-space argument in Lemma 7.2

The augmented constraint records the divergence and the axial integral.
After lifting these data, apply Lax–Milgram on the constraint kernel.
The residual vanishes on that kernel and factors through the constraint.
Riesz representation gives the pressure and axial multiplier.
-/

namespace DropFormation.Manuscript.S07.Lemma02Variational

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

noncomputable section

private def rieszRepresentation (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] : (H →L[ℝ] ℝ) →L[ℝ] H :=
  (toDual ℝ H).symm.toContinuousLinearEquiv.toContinuousLinearMap

private theorem rieszRepresentation_apply {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] (f : H →L[ℝ] ℝ) (w : H) :
    ⟪rieszRepresentation H f, w⟫_ℝ = f w := by
  change (toDual ℝ H ((toDual ℝ H).symm f)) w = f w
  rw [LinearIsometryEquiv.apply_symm_apply]

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

/-- The bound supplied by Korn's inequality on zero-divergence,
zero-axial-integral tests. -/
def CoerciveOnKernel (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ v : V, B v = 0 → c * ‖v‖ * ‖v‖ ≤ a v v

private def restrictForm (a : V →L[ℝ] V →L[ℝ] ℝ) (K : Submodule ℝ V) :
    K →L[ℝ] K →L[ℝ] ℝ :=
  (((compL ℝ K V ℝ).flip K.subtypeL).comp a).comp K.subtypeL

private theorem coercive_restrictForm (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q)
    (ha : CoerciveOnKernel a B) : IsCoercive (restrictForm a B.ker) := by
  obtain ⟨c, hc, h⟩ := ha
  exact ⟨c, hc, fun v ↦ h v v.property⟩

private def liftedData (E : Q →L[ℝ] V) : ((V →L[ℝ] ℝ) × Q) →L[ℝ] V :=
  E.comp (snd ℝ (V →L[ℝ] ℝ) Q)

private def restrictedLoad (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) : ((V →L[ℝ] ℝ) × Q) →L[ℝ] B.ker →L[ℝ] ℝ :=
  ((compL ℝ B.ker V ℝ).flip B.ker.subtypeL).comp
    (fst ℝ (V →L[ℝ] ℝ) Q - a.comp (liftedData E))

variable [CompleteSpace V]

private def kernelCorrection (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (ha : CoerciveOnKernel a B) :
    ((V →L[ℝ] ℝ) × Q) →L[ℝ] B.ker :=
  (coercive_restrictForm a B ha).continuousLinearEquivOfBilin.symm.toContinuousLinearMap.comp
    ((rieszRepresentation B.ker).comp (restrictedLoad a B E))

private theorem kernelCorrection_spec (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (ha : CoerciveOnKernel a B) (x : (V →L[ℝ] ℝ) × Q)
    (v : B.ker) : a (kernelCorrection a B E ha x : V) v = x.1 v - a (E x.2) v := by
  let h := coercive_restrictForm a B ha
  change restrictForm a B.ker (kernelCorrection a B E ha x) v = restrictedLoad a B E x v
  rw [← h.continuousLinearEquivOfBilin_apply]
  change ⟪h.continuousLinearEquivOfBilin
    (h.continuousLinearEquivOfBilin.symm (rieszRepresentation B.ker (restrictedLoad a B E x))),
    v⟫_ℝ = restrictedLoad a B E x v
  rw [ContinuousLinearEquiv.apply_symm_apply, rieszRepresentation_apply]

private def liftedVelocity (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (ha : CoerciveOnKernel a B) :
    ((V →L[ℝ] ℝ) × Q) →L[ℝ] V :=
  B.ker.subtypeL.comp (kernelCorrection a B E ha) + liftedData E

variable [CompleteSpace Q]

/-- The continuous linear weak solution operator, built from the bounded
constraint lift, the inverse on the kernel, and the Riesz map. -/
def solve (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q) (E : Q →L[ℝ] V)
    (ha : CoerciveOnKernel a B) : ((V →L[ℝ] ℝ) × Q) →L[ℝ] V × Q :=
  let u := liftedVelocity a B E ha
  let residual := a.comp u - fst ℝ (V →L[ℝ] ℝ) Q
  let p := (rieszRepresentation Q).comp (((compL ℝ Q V ℝ).flip E).comp residual)
  u.prod p

/-- The solution satisfies the prescribed constraint and the weak equation.
The minus sign gives the stress convention of Lemma 7.2. -/
theorem solve_spec (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q) (E : Q →L[ℝ] V)
    (hE : Function.RightInverse E B) (ha : CoerciveOnKernel a B)
    (x : (V →L[ℝ] ℝ) × Q) :
    B (solve a B E ha x).1 = x.2 ∧
      ∀ v : V, a (solve a B E ha x).1 v - ⟪(solve a B E ha x).2, B v⟫_ℝ = x.1 v := by
  let w := kernelCorrection a B E ha x
  let u := liftedVelocity a B E ha x
  let R := a u - x.1
  change B u = x.2 ∧ ∀ v : V, a u v - ⟪rieszRepresentation Q (R.comp E), B v⟫_ℝ = x.1 v
  have hu : u = (w : V) + E x.2 := rfl
  have hw : B (w : V) = 0 := w.property
  refine ⟨by rw [hu, map_add, hw, zero_add, hE], ?_⟩
  have hR (v : V) (hv : B v = 0) : R v = 0 := by
    have hv' : a (w : V) v = x.1 v - a (E x.2) v :=
      kernelCorrection_spec a B E ha x ⟨v, hv⟩
    change a u v - x.1 v = 0
    rw [hu, map_add, add_apply, hv']
    linarith
  intro v
  have hKer : B (v - E (B v)) = 0 := by rw [map_sub, hE, sub_self]
  have hFactor : R v = R (E (B v)) := sub_eq_zero.mp
    ((map_sub R _ _).symm.trans (hR _ hKer))
  rw [rieszRepresentation_apply, ContinuousLinearMap.comp_apply, ← hFactor]
  change a u v - (a u v - x.1 v) = x.1 v
  linarith

omit [CompleteSpace V] [CompleteSpace Q] in
private theorem homogeneous_unique (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (hE : Function.RightInverse E B) (ha : CoerciveOnKernel a B)
    {u : V} {p : Q} (hu : B u = 0) (hp : ∀ v : V, a u v - ⟪p, B v⟫_ℝ = 0) :
    u = 0 ∧ p = 0 := by
  obtain ⟨c, hc, hcoercive⟩ := ha
  have haZero : a u u = 0 := by simpa only [hu, inner_zero_right, sub_zero] using hp u
  have hVel : u = 0 := by
    by_contra h
    have hpos : 0 < c * ‖u‖ * ‖u‖ := mul_pos (mul_pos hc (norm_pos_iff.mpr h)) (norm_pos_iff.mpr h)
    linarith only [hcoercive u hu, haZero, hpos]
  have hPress := hp (E p)
  have hZero : a u (E p) = 0 := by simp [hVel]
  rw [hZero, hE p, zero_sub, neg_eq_zero] at hPress
  exact ⟨hVel, real_inner_self_nonpos.mp hPress.le⟩

theorem solve_unique (a : V →L[ℝ] V →L[ℝ] ℝ) (B : V →L[ℝ] Q) (E : Q →L[ℝ] V)
    (hE : Function.RightInverse E B) (ha : CoerciveOnKernel a B)
    (x : (V →L[ℝ] ℝ) × Q) {u : V} {p : Q} (hu : B u = x.2)
    (hp : ∀ v : V, a u v - ⟪p, B v⟫_ℝ = x.1 v) :
    (u, p) = solve a B E ha x := by
  obtain ⟨hB, hWeak⟩ := solve_spec a B E hE ha x
  have hVel : B (u - (solve a B E ha x).1) = 0 := by rw [map_sub, hu, hB, sub_self]
  have hEq (v : V) :
      a (u - (solve a B E ha x).1) v - ⟪p - (solve a B E ha x).2, B v⟫_ℝ = 0 := by
    rw [map_sub, sub_apply, inner_sub_left]
    linarith only [hp v, hWeak v]
  obtain ⟨h₁, h₂⟩ := homogeneous_unique a B E hE ha hVel hEq
  exact Prod.ext (sub_eq_zero.mp h₁) (sub_eq_zero.mp h₂)

omit [CompleteSpace V] [CompleteSpace Q] in
/-- Testing with a rigid axial translation fixes the axial multiplier. -/
theorem axialMultiplier_eq (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (M L : V →L[ℝ] ℝ) (u e : V) (p : Q) (ℓ : ℝ)
    (ha : a u e = 0) (hD : D e = 0) (hM : M e ≠ 0)
    (hWeak : ∀ v : V, a u v - ⟪p, D v⟫_ℝ - ℓ * M v = L v) :
    ℓ = -(L e) / M e := by
  apply (eq_div_iff hM).2
  have h := hWeak e
  rw [ha, hD, inner_zero_right, sub_zero, zero_sub] at h
  linarith

end

end DropFormation.Manuscript.S07.Lemma02Variational
