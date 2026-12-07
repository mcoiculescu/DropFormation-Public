import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# From the fixed-label velocity to the Eulerian center
-/

namespace DropFormation.Manuscript.S08.CentreTimeLimit

open Asymptotics Filter Set
open scoped Topology

/-- An error `o((T-t)^(β-1))` in velocity gives `o((T-t)^β)` in position. -/
theorem position_isLittleO_of_velocity {a T β zlim : ℝ} {z v : ℝ → ℝ}
    (ha : a < T) (hβ : 0 < β) (hz : Tendsto z (𝓝[<] T) (𝓝 zlim))
    (hv : ∀ t ∈ Ioo a T, HasDerivAt z (v t) t)
    (hvRate : v =o[𝓝[<] T] fun t => (T - t) ^ (β - 1)) :
    (fun t => z t - zlim) =o[𝓝[<] T] fun t => (T - t) ^ β := by
  rw [isLittleO_iff] at hvRate ⊢
  intro ε hε
  obtain ⟨b, hb, hTail⟩ := (mem_nhdsLT_iff_exists_Ioo_subset' ha).mp (hvRate (mul_pos hε hβ))
  let W := Ioo (max a b) T
  let w (t : ℝ) := ε * (T - t) ^ β
  let r (t : ℝ) := ε * β * (T - t) ^ (β - 1)
  have hW : ∀ᶠ t in 𝓝[<] T, t ∈ W := Ioo_mem_nhdsLT (max_lt ha hb)
  have hWa : W ⊆ Ioo a T := fun _ ht => ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩
  have hWb : W ⊆ Ioo b T := fun _ ht => ⟨(le_max_right _ _).trans_lt ht.1, ht.2⟩
  have hBound (t : ℝ) (ht : t ∈ W) : |v t| ≤ r t := by
    have hPos : 0 < T - t := sub_pos.mpr ht.2
    have hb := hTail (hWb ht)
    change ‖v t‖ ≤ ε * β * ‖(T - t) ^ (β - 1)‖ at hb
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hPos.le _), r] using hb
  have hwDeriv (t : ℝ) (ht : t ∈ W) : HasDerivAt w (-r t) t := by
    have hD : HasDerivAt (fun t => T - t) (-1) t := by
      exact (hasDerivAt_id t).const_sub T
    have hPow := (Real.hasDerivAt_rpow_const (p := β) (Or.inl (sub_pos.mpr ht.2).ne')).comp t hD
    refine (hPow.const_mul ε).congr_deriv ?_
    dsimp only [r]
    ring
  have hPlus (t : ℝ) (ht : t ∈ W) : HasDerivAt (fun u => z u + w u) (v t - r t) t := by
    simpa only [sub_eq_add_neg] using (hv t (hWa ht)).fun_add (hwDeriv t ht)
  have hMinus (t : ℝ) (ht : t ∈ W) : HasDerivAt (fun u => z u - w u) (v t + r t) t := by
    simpa only [sub_neg_eq_add] using (hv t (hWa ht)).fun_sub (hwDeriv t ht)
  have hOpen : IsOpen W := isOpen_Ioo
  have hConvex : Convex ℝ W := convex_Ioo _ _
  have hAnti : AntitoneOn (fun t => z t + w t) W := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos hConvex
      (fun t ht => (hPlus t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hPlus t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact sub_nonpos.mpr ((le_abs_self _).trans (hBound t (interior_subset ht)))
  have hMono : MonotoneOn (fun t => z t - w t) W := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg hConvex
      (fun t ht => (hMinus t ht).continuousAt.continuousWithinAt)
    · intro t ht
      exact (hMinus t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      have h := (abs_le.mp (hBound t (interior_subset ht))).1
      linarith only [h]
  have hId : Tendsto (fun t : ℝ => t) (𝓝[<] T) (𝓝 T) := nhdsWithin_le_nhds
  have hBase : Tendsto (fun t => T - t) (𝓝[<] T) (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := T)).sub hId
  have hw : Tendsto w (𝓝[<] T) (𝓝 0) := by
    have hPow := (Real.continuousAt_rpow_const 0 β (.inr hβ.le)).tendsto.comp hBase
    simpa only [w, Function.comp_apply, Real.zero_rpow hβ.ne', mul_zero] using hPow.const_mul ε
  have hzPlus : Tendsto (fun t => z t + w t) (𝓝[<] T) (𝓝 zlim) := by
    simpa only [add_zero] using hz.add hw
  have hzMinus : Tendsto (fun t => z t - w t) (𝓝[<] T) (𝓝 zlim) := by
    simpa only [sub_zero] using hz.sub hw
  filter_upwards [hW] with t ht
  have hLate : ∀ᶠ τ in 𝓝[<] T, τ ∈ Ioo t T := Ioo_mem_nhdsLT ht.2
  have htNear : ∀ᶠ τ in 𝓝[<] T, t < τ := hLate.mono fun _ hτ => hτ.1
  have hLeft : zlim ≤ z t + w t :=
    le_of_tendsto hzPlus ((hW.and htNear).mono fun _ hτ => hAnti ht hτ.1 hτ.2.le)
  have hRight : z t - w t ≤ zlim :=
    ge_of_tendsto hzMinus ((hW.and htNear).mono fun _ hτ => hMono ht hτ.1 hτ.2.le)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (sub_pos.mpr ht.2).le _)]
  change |z t - zlim| ≤ w t
  exact abs_le.mpr ⟨by linarith only [hLeft], by linarith only [hRight]⟩

end DropFormation.Manuscript.S08.CentreTimeLimit
