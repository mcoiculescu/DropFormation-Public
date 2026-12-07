import DropFormation.Manuscript.AppA.Lemma05TangentDerivatives

/-!
# Mixed tangential derivatives from translated weak solutions

The parameter derivation along one line gives the next adjoint test
derivative. Applying it to the germ of the smooth solution pairing
recovers every mixed derivative of a multi-parameter pullback.
-/

namespace DropFormation.Manuscript.AppA.Lemma05TangentMixed

open Filter MeasureTheory Set TopologicalSpace
open Lemma03Translation Lemma05TangentDerivatives
open scoped ContDiff Distributions Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {W : Opens Cartesian}

def mixedShiftedPair (u : AmbientLp) (B : E →L[ℝ] Cartesian) (φ : 𝓓(W, ℝ)) (z : E) : ℝ :=
  ∫ x : Cartesian, φ (x - B z) * u x

def mixedAdjointTest (B : E →L[ℝ] Cartesian) :
    (n : ℕ) → (Fin n → E) → 𝓓(W, ℝ) → 𝓓(W, ℝ)
  | 0, _, φ => φ
  | n + 1, v, φ => adjointTestDerivative (B (v 0)) (mixedAdjointTest B n (Fin.tail v) φ)

private theorem hasDerivAt_mixedShiftedPair_line (u : AmbientLp) (B : E →L[ℝ] Cartesian)
    (φ : 𝓓(W, ℝ)) (z v : E) :
    HasDerivAt (fun t : ℝ => mixedShiftedPair u B φ (z + t • v))
      (mixedShiftedPair u B (adjointTestDerivative (B v) φ) z) 0 := by
  let U := translateLp volume (B z) u
  have hU : U =ᵐ[(volume : Measure Cartesian)] fun x => u (x + B z) :=
    Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume (B z))
  have hSlice (ψ : 𝓓(W, ℝ)) (t : ℝ) :
      mixedShiftedPair u B ψ (z + t • v) = shiftedPair U (B v) ψ t := by
    calc
      _ = ∫ x : Cartesian, ψ (x + B z - B (z + t • v)) * u (x + B z) := by
        have hmp : MeasurePreserving (MeasurableEquiv.addRight (B z)) volume volume :=
          measurePreserving_add_right (volume : Measure Cartesian) (B z)
        simpa only [mixedShiftedPair, MeasurableEquiv.coe_addRight, add_sub_cancel_right] using
          (hmp.integral_comp' (fun x : Cartesian => ψ (x - B (z + t • v)) * u x)).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [hU] with x hx
        have hArg : x + B z - B (z + t • v) = x - t • B v := by
          rw [map_add, map_smul]
          abel
        rw [hArg, hx]
  have hAt := hasDerivAt_shiftedPair U (B v) φ 0
  rw [← funext (hSlice φ), ← hSlice (adjointTestDerivative (B v) φ) 0, zero_smul, add_zero] at hAt
  exact hAt

private theorem eventually_iteratedFDeriv_eq (u : AmbientLp) (B : E →L[ℝ] Cartesian)
    (φ : 𝓓(W, ℝ)) {g : E → ℝ} (hPair : g =ᶠ[𝓝 (0 : E)] mixedShiftedPair u B φ)
    (n : ℕ) (hg : ContDiffAt ℝ n g 0) (v : Fin n → E) :
    (fun z => iteratedFDeriv ℝ n g z v) =ᶠ[𝓝 (0 : E)]
      mixedShiftedPair u B (mixedAdjointTest B n v φ) := by
  induction n with
  | zero => simpa only [iteratedFDeriv_zero_apply, mixedAdjointTest] using hPair
  | succ n ih =>
    have hPrev := ih (hg.of_le (by exact_mod_cast Nat.le_succ n)) (Fin.tail v)
    filter_upwards [eventually_eventually_nhds.2 hPrev, hg.eventually (by simp)] with z hz hgz
    have hDiff := hgz.differentiableAt_iteratedFDeriv (m := n) (by exact_mod_cast Nat.lt_succ_self n)
    rw [hDiff.iteratedFDeriv_succ_apply_left']
    let ψ := mixedAdjointTest B n (Fin.tail v) φ
    let H := fun y => iteratedFDeriv ℝ n g y (Fin.tail v)
    have hLine : HasDerivAt (fun t : ℝ => z + t • v 0) (v 0) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (v 0)).const_add z
    have hTendsto : Tendsto (fun t : ℝ => z + t • v 0) (𝓝 0) (𝓝 z) := by
      simpa only [zero_smul, add_zero] using hLine.continuousAt.tendsto
    have hSliceEq : (fun t : ℝ => H (z + t • v 0)) =ᶠ[𝓝 0]
        fun t => mixedShiftedPair u B ψ (z + t • v 0) :=
      Filter.EventuallyEq.comp_tendsto hz hTendsto
    have hH : HasFDerivAt H (fderiv ℝ H z) (z + (0 : ℝ) • v 0) := by
      simpa only [zero_smul, add_zero] using
        (hDiff.continuousMultilinear_apply_const (Fin.tail v)).hasFDerivAt
    have hA := hH.comp_hasDerivAt 0 hLine
    have hB := (hasDerivAt_mixedShiftedPair_line u B ψ z (v 0)).congr_of_eventuallyEq hSliceEq
    exact hA.unique hB

/-- The mixed parameter derivative of the translated (L²) field is
the physical mixed weak derivative on the plateau, against every scalar
test supported there. -/
theorem iteratedFDeriv_is_mixed_weak_derivative {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (hSub : (W : Set Cartesian) ⊆ Ω) (u : AmbientLp) (B : E →L[ℝ] Cartesian)
    (F : E → PatchLp Ω) (n : ℕ) (hF : ContDiffAt ℝ n F 0) (v : Fin n → E)
    (hCov : ∀ᶠ z in 𝓝 (0 : E), ∀ᵐ x ∂volume.restrict Ω,
      x ∈ (W : Set Cartesian) → F z x = u (x + B z)) (φ : 𝓓(W, ℝ)) :
    pairing Ω φ (iteratedFDeriv ℝ n F 0 v) =
      ∫ x : Cartesian, mixedAdjointTest B n v φ x * u x := by
  have hPair : (fun z => pairing Ω φ (F z)) =ᶠ[𝓝 (0 : E)] mixedShiftedPair u B φ := by
    filter_upwards [hCov] with z hz
    simpa only [shiftedPair, mixedShiftedPair, one_smul] using
      pairing_eq_shiftedPair_of_ae hΩ hSub φ (F z) u (B z) 1
        (by simpa only [one_smul] using hz)
  have hg : ContDiffAt ℝ n (fun z => pairing Ω φ (F z)) 0 :=
    (pairing Ω φ).contDiff.contDiffAt.comp 0 hF
  have hEq := (eventually_iteratedFDeriv_eq u B φ hPair n hg v).eq_of_nhds
  change iteratedFDeriv ℝ n ((pairing Ω φ) ∘ F) 0 v = _ at hEq
  rw [(pairing Ω φ).iteratedFDeriv_comp_left hF le_rfl] at hEq
  change pairing Ω φ (iteratedFDeriv ℝ n F 0 v) =
    mixedShiftedPair u B (mixedAdjointTest B n v φ) 0 at hEq
  simpa only [mixedShiftedPair, map_zero, sub_zero] using hEq

end

end DropFormation.Manuscript.AppA.Lemma05TangentMixed
