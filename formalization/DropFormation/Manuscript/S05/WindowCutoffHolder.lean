import DropFormation.Manuscript.S06.Prop01HolderCalculus
import Mathlib.Order.Interval.Set.ProjIcc
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Whole-line Hölder bounds after the spatial cutoff

On the support of the spatial cutoff, the scaled coordinate belongs to
the common central interval. Projection onto that interval extends the
pointwise Hölder inequalities to all pairs on the line.
-/

namespace DropFormation.Manuscript.S05.WindowCutoffHolder

open Set S06.Prop01HolderCalculus

/-- Multiplication by a supported cutoff extends a Hölder bound from
its containing interval to the whole line. -/
theorem holder_cutoff {φ f : ℝ → ℝ} {a σ P N : ℝ} (ha : 0 ≤ a) (hσ : 0 ≤ σ)
    (hφ : HolderBound univ σ P P φ) (hSupport : ∀ y ∉ Icc (-a) a, φ y = 0)
    (hf : HolderBound (Icc (-a) a) σ N N f) :
    HolderBound univ σ (2 * P * N) (2 * P * N) (fun y => φ y * f y) := by
  have ha' : -a ≤ a := (neg_nonpos.mpr ha).trans ha
  let π (y : ℝ) : ℝ := projIcc (-a) a ha' y
  have hMap : MapsTo π univ (Icc (-a) a) := fun y _ => (projIcc (-a) a ha' y).property
  have hLip (x : ℝ) (_ : x ∈ univ) (y : ℝ) (_ : y ∈ univ) :
      |π y - π x| ≤ 1 * |y - x| := by
    have h := (LipschitzWith.projIcc ha').dist_le_mul y x
    simpa only [π, Subtype.dist_eq, Real.dist_eq, NNReal.coe_one] using h
  have hProj : HolderBound univ σ N N (f ∘ π) := by
    simpa only [Real.one_rpow, mul_one] using hf.comp hσ zero_le_one hMap hLip
  refine (hφ.mul_same hProj).congr ?_
  intro y _
  by_cases hy : y ∈ Icc (-a) a
  · have hProjY : π y = y := congrArg Subtype.val (projIcc_of_mem (h := ha') hy)
    simp only [Function.comp_apply, hProjY]
  · simp only [hSupport y hy, zero_mul]

/-- The dilation `y ↦ λ y` has the stated Hölder loss on the support of
the spatial cutoff. -/
theorem holder_cutoff_dilate {φ f : ℝ → ℝ} {a b σ P N scale L : ℝ}
    (hb : 0 ≤ b) (hσ : 0 ≤ σ) (hscale : 0 < scale) (hL : 1 ≤ L) (hScale : scale ≤ L)
    (hRadius : b * scale ≤ a) (hφ : HolderBound univ σ P P φ)
    (hSupport : ∀ y ∉ Icc (-b) b, φ y = 0) (hf : HolderBound (Icc (-a) a) σ N N f) :
    HolderBound univ σ (2 * P * (N * L ^ σ)) (2 * P * (N * L ^ σ))
      (fun y => φ y * f (scale * y)) := by
  have hMap : MapsTo (fun y : ℝ => scale * y) (Icc (-b) b) (Icc (-a) a) := by
    intro y hy
    have hLow := mul_le_mul_of_nonneg_left hy.1 hscale.le
    have hHigh := mul_le_mul_of_nonneg_left hy.2 hscale.le
    exact ⟨by linarith only [hLow, hRadius], by linarith only [hHigh, hRadius]⟩
  have hLip (x : ℝ) (_ : x ∈ Icc (-b) b) (y : ℝ) (_ : y ∈ Icc (-b) b) :
      |scale * y - scale * x| ≤ L * |y - x| := by
    rw [← mul_sub, abs_mul, abs_of_pos hscale]
    exact mul_le_mul_of_nonneg_right hScale (abs_nonneg _)
  have h := hf.comp hσ (zero_le_one.trans hL) hMap hLip
  exact holder_cutoff hb hσ hφ hSupport
    (h.weaken (le_mul_of_one_le_right hf.bound_nonneg (Real.one_le_rpow hL hσ)) le_rfl)

/-- The three terms remaining after the dilated cylinder operator is
subtracted from the cutoff equation. -/
noncomputable def cutoffForcing (c ψ : ℝ) (φ v comm H : ℝ → ℝ) (y : ℝ) : ℝ :=
  c * (φ y * v y) + ψ * comm y + ψ * (φ y * H y)

theorem holder_cutoffForcing {c ψ : ℝ} {φ v comm H : ℝ → ℝ} {σ V C W : ℝ}
    (hV : HolderBound univ σ V V (fun y => φ y * v y))
    (hC : HolderBound univ σ C C comm)
    (hW : HolderBound univ σ W W (fun y => φ y * H y)) :
    HolderBound univ σ (|c| * V + |ψ| * C + |ψ| * W)
      (|c| * V + |ψ| * C + |ψ| * W) (cutoffForcing c ψ φ v comm H) :=
  ((hV.scale c).add_same (hC.scale ψ)).add_same (hW.scale ψ)

/-- The local ninth jet and local commutator have the five-sixths
interpolation loss. The screened commutator and the nonlinear forcing
have each been absorbed by the small centre scale. -/
theorem holder_cutoffForcing_of_absorption {c ψ : ℝ} {φ v localComm remoteComm H : ℝ → ℝ}
    {σ κ ε B P K C : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (hP : 0 ≤ P) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hc : |c| ≤ K) (hψ : |ψ| ≤ K)
    (hV : HolderBound univ σ (P * (C * ε ^ κ * (1 + B) ^ (5 / 6 : ℝ)))
      (P * (C * ε ^ κ * (1 + B) ^ (5 / 6 : ℝ))) (fun y => φ y * v y))
    (hLocal : HolderBound univ σ (C * ε ^ κ * (1 + B) ^ (5 / 6 : ℝ))
      (C * ε ^ κ * (1 + B) ^ (5 / 6 : ℝ)) localComm)
    (hRemote : HolderBound univ σ (ε ^ κ) (ε ^ κ) remoteComm)
    (hH : HolderBound univ σ (P * ε ^ κ) (P * ε ^ κ) (fun y => φ y * H y)) :
    let A := K * (P + 1) * (C + 1) * (ε ^ κ * (1 + (1 + B) ^ (5 / 6 : ℝ)))
    HolderBound univ σ A A (cutoffForcing c ψ φ v (fun y => localComm y + remoteComm y) H) := by
  let Q := (1 + B) ^ (5 / 6 : ℝ)
  let U := ε ^ κ
  have hU : 0 ≤ U := Real.rpow_nonneg hε.le _
  have hQ : 0 ≤ Q := Real.rpow_nonneg (by linarith only [hB]) _
  have hCap : |c| * (P * (C * U * Q)) + |ψ| * (C * U * Q + U) + |ψ| * (P * U) ≤
      K * (P + 1) * (C + 1) * (U * (1 + Q)) := by
    calc
      _ ≤ K * (P * (C * U * Q)) + K * (C * U * Q + U) + K * (P * U) := by
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right hc (by positivity))
          (mul_le_mul_of_nonneg_right hψ (by positivity))) (mul_le_mul_of_nonneg_right hψ (by positivity))
      _ = (K * (P + 1) * U) * (C * Q + 1) := by ring
      _ ≤ (K * (P + 1) * U) * ((C + 1) * (1 + Q)) := by
        apply mul_le_mul_of_nonneg_left (by nlinarith only [hC, hQ]) (by positivity)
      _ = _ := by ring
  exact (holder_cutoffForcing hV (hLocal.add_same hRemote) hH).weaken hCap hCap

end DropFormation.Manuscript.S05.WindowCutoffHolder
