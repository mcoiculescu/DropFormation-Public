import DropFormation.Manuscript.S07.Lemma02Variational
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The shifted-cap mixed inverse in Lemma A.5

The divergence lift prescribes the divergence component. The kernel
Lax–Milgram solve and the pressure reconstructed from the residual on the
lift are the same Hilbert-space argument as in Lemma 7.2. The bounded
forward map and the constructed solve are inverse to one another.
-/

namespace DropFormation.Manuscript.AppA.Lemma05MixedInverse

open ContinuousLinearMap InnerProductSpace
open scoped InnerProductSpace

open DropFormation.Manuscript.S07.Lemma02Variational (CoerciveOnKernel solve solve_spec solve_unique)

noncomputable section

variable {V Q : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]

private def pressureLoad (D : V →L[ℝ] Q) : Q →L[ℝ] V →L[ℝ] ℝ :=
  ((compL ℝ V Q ℝ).flip D).comp (innerSL ℝ : Q →L[ℝ] Q →L[ℝ] ℝ)

/-- The mixed weak operator, with the pressure sign of the Stokes stress. -/
def mixedOperator (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q) :
    (V × Q) →L[ℝ] (V →L[ℝ] ℝ) × Q :=
  ((a.comp (fst ℝ V Q)) - (pressureLoad D).comp (snd ℝ V Q)).prod (D.comp (fst ℝ V Q))

@[simp]
theorem mixedOperator_momentum (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (u : V) (p : Q) (v : V) :
    (mixedOperator a D (u, p)).1 v = a u v - ⟪p, D v⟫_ℝ :=
  rfl

@[simp]
theorem mixedOperator_divergence (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (u : V) (p : Q) :
    (mixedOperator a D (u, p)).2 = D u :=
  rfl

variable [CompleteSpace V] [CompleteSpace Q]

private theorem operator_solve (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (hE : Function.RightInverse E D) (ha : CoerciveOnKernel a D)
    (x : (V →L[ℝ] ℝ) × Q) :
    mixedOperator a D (solve a D E ha x) = x := by
  obtain ⟨hDiv, hMom⟩ := solve_spec a D E hE ha x
  apply Prod.ext
  · apply ContinuousLinearMap.ext
    intro v
    change a (solve a D E ha x).1 v - ⟪(solve a D E ha x).2, D v⟫_ℝ = x.1 v
    exact hMom v
  · exact hDiv

private theorem solve_operator (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (hE : Function.RightInverse E D) (ha : CoerciveOnKernel a D)
    (w : V × Q) :
    solve a D E ha (mixedOperator a D w) = w := by
  rcases w with ⟨u, p⟩
  exact (solve_unique a D E hE ha (mixedOperator a D (u, p))
    (u := u) (p := p) rfl (fun _ => rfl)).symm

/-- The bounded mixed inverse at a smooth cap. The right inverse of divergence is unrestricted in
the divergence data, and coercivity of the shifted form is used on the solenoidal kernel. -/
def mixedInverse (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (hE : Function.RightInverse E D) (ha : CoerciveOnKernel a D) :
    ((V →L[ℝ] ℝ) × Q) ≃L[ℝ] (V × Q) :=
  ContinuousLinearEquiv.equivOfInverse (solve a D E ha) (mixedOperator a D)
    (operator_solve a D E hE ha) (solve_operator a D E hE ha)

@[simp]
theorem mixedInverse_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (hE : Function.RightInverse E D) (ha : CoerciveOnKernel a D)
    (x : (V →L[ℝ] ℝ) × Q) :
    mixedInverse a D E hE ha x = solve a D E ha x :=
  rfl

@[simp]
theorem mixedInverse_symm_apply (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (hE : Function.RightInverse E D) (ha : CoerciveOnKernel a D)
    (w : V × Q) :
    (mixedInverse a D E hE ha).symm w = mixedOperator a D w :=
  rfl

theorem mixedInverse_spec (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (hE : Function.RightInverse E D) (ha : CoerciveOnKernel a D)
    (x : (V →L[ℝ] ℝ) × Q) :
    D (mixedInverse a D E hE ha x).1 = x.2 ∧
      ∀ v : V, a (mixedInverse a D E hE ha x).1 v -
        ⟪(mixedInverse a D E hE ha x).2, D v⟫_ℝ = x.1 v :=
  solve_spec a D E hE ha x

omit [CompleteSpace V] in
private theorem abs_bilinear_apply_le (a : V →L[ℝ] V →L[ℝ] ℝ) (u v : V) :
    |a u v| ≤ (‖a‖ * ‖u‖) * ‖v‖ := by
  rw [← Real.norm_eq_abs]
  exact ((a u).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (a.le_opNorm u) (norm_nonneg v))

/-- Datawise bounds for the inverse. The constants depend only on the form, the divergence lift,
and the positive coercivity constant. -/
theorem mixedInverse_bounds (a : V →L[ℝ] V →L[ℝ] ℝ) (D : V →L[ℝ] Q)
    (E : Q →L[ℝ] V) (hE : Function.RightInverse E D)
    {c : ℝ} (hc : 0 < c) (hCoercive : ∀ w : V, D w = 0 → c * ‖w‖ * ‖w‖ ≤ a w w)
    (x : (V →L[ℝ] ℝ) × Q) :
    let ha : CoerciveOnKernel a D := ⟨c, hc, hCoercive⟩
    let y := mixedInverse a D E hE ha x
    let U := (‖x.1‖ + (‖a‖ * ‖E‖) * ‖x.2‖) / c + ‖E‖ * ‖x.2‖
    ‖y.1‖ ≤ U ∧ ‖y.2‖ ≤ (‖a‖ * U + ‖x.1‖) * ‖E‖ := by
  let ha : CoerciveOnKernel a D := ⟨c, hc, hCoercive⟩
  let y := mixedInverse a D E hE ha x
  let u := y.1
  let p := y.2
  let w := u - E x.2
  let U := (‖x.1‖ + (‖a‖ * ‖E‖) * ‖x.2‖) / c + ‖E‖ * ‖x.2‖
  change ‖u‖ ≤ U ∧ ‖p‖ ≤ (‖a‖ * U + ‖x.1‖) * ‖E‖
  obtain ⟨hDiv, hMom⟩ := mixedInverse_spec a D E hE ha x
  change D u = x.2 at hDiv
  have hWeak (v : V) : a u v - ⟪p, D v⟫_ℝ = x.1 v := hMom v
  have hwZero : D w = 0 := by
    change D (u - E x.2) = 0
    rw [map_sub, hDiv, hE, sub_self]
  have hEnergy : a w w = x.1 w - a (E x.2) w := by
    have h := hWeak w
    rw [hwZero, inner_zero_right, sub_zero] at h
    have hA : a w = a u - a (E x.2) := map_sub a u (E x.2)
    rw [hA, sub_apply, h]
  have hwBound : c * ‖w‖ ≤ ‖x.1‖ + (‖a‖ * ‖E‖) * ‖x.2‖ := by
    by_cases hw : w = 0
    · rw [hw, norm_zero, mul_zero]
      positivity
    · have hWPos : 0 < ‖w‖ := norm_pos_iff.mpr hw
      apply (mul_le_mul_iff_left₀ hWPos).mp
      calc
        c * ‖w‖ * ‖w‖ ≤ a w w := hCoercive w hwZero
        _ = x.1 w - a (E x.2) w := hEnergy
        _ ≤ |x.1 w| + |a (E x.2) w| := by
          simpa only [sub_neg_eq_add] using
            sub_le_sub (le_abs_self (x.1 w)) (neg_abs_le (a (E x.2) w))
        _ ≤ ‖x.1‖ * ‖w‖ + ((‖a‖ * ‖E x.2‖) * ‖w‖) := by
          exact add_le_add (by rw [← Real.norm_eq_abs]; exact x.1.le_opNorm w)
            (abs_bilinear_apply_le a (E x.2) w)
        _ ≤ ‖x.1‖ * ‖w‖ + (‖a‖ * (‖E‖ * ‖x.2‖)) * ‖w‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (E.le_opNorm x.2) (norm_nonneg a)) (norm_nonneg w))
        _ = (‖x.1‖ + (‖a‖ * ‖E‖) * ‖x.2‖) * ‖w‖ := by ring
  have huBound : ‖u‖ ≤ U := by
    have hwNorm : ‖w‖ ≤ (‖x.1‖ + (‖a‖ * ‖E‖) * ‖x.2‖) / c :=
      (le_div_iff₀ hc).mpr (by simpa only [mul_comm (‖w‖ : ℝ) c] using hwBound)
    have he : w + E x.2 = u := sub_add_cancel u (E x.2)
    calc
      ‖u‖ = ‖w + E x.2‖ := congrArg norm he.symm
      _ ≤ ‖w‖ + ‖E x.2‖ := norm_add_le _ _
      _ ≤ U := add_le_add hwNorm (E.le_opNorm x.2)
  have hU : 0 ≤ U := (norm_nonneg u).trans huBound
  refine ⟨huBound, ?_⟩
  by_cases hp : p = 0
  · rw [hp, norm_zero]
    positivity
  · have hPPos : 0 < ‖p‖ := norm_pos_iff.mpr hp
    have hpWeak := hWeak (E p)
    rw [hE, real_inner_self_eq_norm_sq] at hpWeak
    apply (mul_le_mul_iff_left₀ hPPos).mp
    calc
      ‖p‖ * ‖p‖ = a u (E p) - x.1 (E p) := by
        rw [← sq]
        linarith only [hpWeak]
      _ ≤ |a u (E p)| + |x.1 (E p)| := by
        simpa only [sub_neg_eq_add] using
          sub_le_sub (le_abs_self (a u (E p))) (neg_abs_le (x.1 (E p)))
      _ ≤ ((‖a‖ * ‖u‖) + ‖x.1‖) * ‖E p‖ := by
        rw [add_mul]
        exact add_le_add (abs_bilinear_apply_le a u (E p))
          (by rw [← Real.norm_eq_abs]; exact x.1.le_opNorm (E p))
      _ ≤ (‖a‖ * U + ‖x.1‖) * (‖E‖ * ‖p‖) :=
        mul_le_mul
          (add_le_add (mul_le_mul_of_nonneg_left huBound (norm_nonneg a)) le_rfl)
          (E.le_opNorm p) (norm_nonneg _) (by positivity)
      _ = ((‖a‖ * U + ‖x.1‖) * ‖E‖) * ‖p‖ := (mul_assoc _ _ _).symm

end

end DropFormation.Manuscript.AppA.Lemma05MixedInverse
