import DropFormation.Manuscript.S08.CentreTimeLimit
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.FieldSimp

/-!
# The fixed center on the Eulerian similarity scale
-/

namespace DropFormation.Manuscript.S08.CentreScaling

open Asymptotics Filter Set
open scoped Topology

/-- The scalar length and mass asymptotics convert the vanishing normalized velocity. -/
theorem centre_velocity_isLittleO {ι : Type*} {l : Filter ι} {δ c lengthScale : ℝ}
    {m ell τ I v : ι → ℝ} (hc : 0 < c)
    (hτ : ∀ᶠ t in l, 0 < τ t) (hm : ∀ᶠ t in l, 0 < m t)
    (hMass : Tendsto (fun t => m t / τ t) l (𝓝 c))
    (hLength : Tendsto (fun t => ell t / τ t ^ δ) l (𝓝 lengthScale))
    (hIntegral : Tendsto I l (𝓝 0)) (hVelocity : ∀ᶠ t in l, v t = ell t / m t ^ 3 * I t) :
    v =o[l] (fun t => τ t ^ (δ - 3)) := by
  have hScale := hLength.div (hMass.pow 3) (pow_ne_zero 3 hc.ne')
  have hProd := hScale.mul hIntegral
  rw [mul_zero] at hProd
  apply (isLittleO_iff_tendsto' ?_).mpr
  · refine hProd.congr' ?_
    filter_upwards [hVelocity, hτ, hm] with t hv ht hmt
    change ((ell t / τ t ^ δ) / (m t / τ t) ^ 3) * I t = v t / τ t ^ (δ - 3)
    have hPower : τ t ^ δ = τ t ^ 3 * τ t ^ (δ - 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_add ht]
      congr 1
      push_cast
      ring
    rw [hv, hPower]
    field_simp [ht.ne', hmt.ne', (Real.rpow_pos_of_pos ht (δ - 3)).ne']
  · exact hτ.mono fun t ht hz => False.elim ((Real.rpow_pos_of_pos ht (δ - 3)).ne' hz)

/-- The graph at the fixed label lies within a little-oh error of its limiting Eulerian point. -/
theorem centre_position_isLittleO {a T δ c lengthScale zlim : ℝ} {m ell I v z : ℝ → ℝ}
    (ha : a < T) (hδ : 2 < δ) (hc : 0 < c)
    (hm : ∀ᶠ t in 𝓝[<] T, 0 < m t)
    (hMass : Tendsto (fun t => m t / (T - t)) (𝓝[<] T) (𝓝 c))
    (hLength : Tendsto (fun t => ell t / (T - t) ^ δ) (𝓝[<] T) (𝓝 lengthScale))
    (hIntegral : Tendsto I (𝓝[<] T) (𝓝 0))
    (hVelocity : ∀ᶠ t in 𝓝[<] T, v t = ell t / m t ^ 3 * I t)
    (hz : Tendsto z (𝓝[<] T) (𝓝 zlim))
    (hDerivative : ∀ t ∈ Ioo a T, HasDerivAt z (v t) t) :
    (fun t => z t - zlim) =o[𝓝[<] T] fun t => (T - t) ^ (δ - 2) := by
  have hTime : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
  have hVelocityRate := centre_velocity_isLittleO hc
    (hTime.mono fun _ ht => sub_pos.mpr ht) hm hMass hLength hIntegral hVelocity
  exact CentreTimeLimit.position_isLittleO_of_velocity ha (sub_pos.mpr hδ) hz hDerivative
    (by simpa only [show δ - 2 - 1 = δ - 3 by ring] using hVelocityRate)

/-- The normalized offset in the Eulerian similarity coordinate tends to zero. -/
theorem normalizedCentreOffset_tendsto_zero {T δ lengthScale zlim : ℝ} {z : ℝ → ℝ}
    (hOffset : (fun t => z t - zlim) =o[𝓝[<] T] fun t => (T - t) ^ (δ - 2)) :
    Tendsto (fun t => (z t - zlim) / (lengthScale * (T - t) ^ (δ - 2))) (𝓝[<] T) (𝓝 0) := by
  have hLate : ∀ᶠ t in 𝓝[<] T, t < T := self_mem_nhdsWithin
  have hNz : ∀ᶠ t in 𝓝[<] T, (T - t) ^ (δ - 2) ≠ 0 :=
    hLate.mono fun _ ht => (Real.rpow_pos_of_pos (sub_pos.mpr ht) _).ne'
  have hRatio := (isLittleO_iff_tendsto' (hNz.mono fun _ h hz => False.elim (h hz))).mp hOffset
  simpa only [div_div, mul_comm lengthScale, zero_div] using hRatio.div_const lengthScale

end DropFormation.Manuscript.S08.CentreScaling
