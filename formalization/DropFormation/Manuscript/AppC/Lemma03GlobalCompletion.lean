import DropFormation.Manuscript.AppC.Lemma03Exhaustion
import DropFormation.Manuscript.AppC.Lemma03LocalCompleteness

/-!
# Realizing a limit of finite-energy velocities

The limiting gradient is global. The limiting velocity is obtained on
successive bounded axial cuts and then glued from the compatible local
limits. The weak derivative identity survives this construction.
-/

namespace DropFormation.Manuscript.AppC.Lemma03GlobalCompletion

open Filter MeasureTheory Set
open AppA.Lemma03LocalMollify (WeakDerivative)
open AppA.Lemma03PhysicalH1 (weakDerivative_congr weakH1Jets)
open Lemma03Exhaustion Lemma03LocalCompleteness
open scoped ENNReal Topology

noncomputable section

private def restrictLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set Cartesian} (h : S ⊆ T) :
    Lp E 2 (volume.restrict T) →L[ℝ] Lp E 2 (volume.restrict S) :=
  Lp.LpToLpOfMeasureLeSMul (c := 1) ENNReal.one_ne_top
    (by simpa only [one_smul] using Measure.restrict_mono_set volume h)

private theorem restrictLp_ae {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set Cartesian} (h : S ⊆ T) (u : Lp E 2 (volume.restrict T)) :
    restrictLp h u =ᵐ[volume.restrict S] u :=
  Lp.coeFn_LpToLpOfMeasureLeSMul ENNReal.one_ne_top _ u

private theorem restrictLp_toLp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S T : Set Cartesian} (h : S ⊆ T) {u : Cartesian → E}
    (hS : MemLp u 2 (volume.restrict S)) (hT : MemLp u 2 (volume.restrict T)) :
    restrictLp h (hT.toLp u) = hS.toLp u := by
  apply Lp.ext
  exact (restrictLp_ae h (hT.toLp u)).trans
    ((hT.coeFn_toLp.filter_mono (ae_mono (Measure.restrict_mono_set volume h))).trans hS.coeFn_toLp.symm)

/-- A limit of global gradients, together with locally Cauchy velocities,
is represented by a global weak jet. The local convergence is retained. -/
theorem exists_weakDerivative_of_cauchy_cuts {Ω : Set Cartesian} (hΩ : MeasurableSet Ω)
    (u : ℕ → Cartesian → Cartesian)
    (A : ℕ → Lp (Cartesian →L[ℝ] Cartesian) 2 (volume.restrict Ω))
    (D : Lp (Cartesian →L[ℝ] Cartesian) 2 (volume.restrict Ω))
    (hA : Tendsto A atTop (𝓝 D))
    (hU : ∀ j n, MemLp (u j) 2 (volume.restrict (centeredCut Ω n)))
    (hWeak : ∀ j n, WeakDerivative volume (centeredCut Ω n) (u j) (A j))
    (hCauchy : ∀ n, CauchySeq (fun j => (hU j n).toLp (u j))) :
    ∃ v : Cartesian → Cartesian,
      WeakDerivative volume Ω v D ∧
      ∃ hv : ∀ n, MemLp v 2 (volume.restrict (centeredCut Ω n)),
        ∀ n, Tendsto (fun j => (hU j n).toLp (u j)) atTop (𝓝 ((hv n).toLp v)) := by
  choose V hV using fun n => cauchySeq_tendsto_of_complete (hCauchy n)
  have hVCompat (n m : ℕ) (hnm : n ≤ m) :
      V m =ᵐ[volume.restrict (centeredCut Ω n)] V n := by
    let hSub := centeredCut_mono (Ω := Ω) hnm
    let ρ := restrictLp (E := Cartesian) hSub
    have hlim₁ : Tendsto (fun j => ρ ((hU j m).toLp (u j))) atTop (𝓝 (ρ (V m))) :=
      (ρ.continuous.tendsto (V m)).comp (hV m)
    have hlim₂ : Tendsto (fun j => ρ ((hU j m).toLp (u j))) atTop (𝓝 (V n)) := by
      have hSeq : (fun j => ρ ((hU j m).toLp (u j))) = fun j => (hU j n).toLp (u j) :=
        funext fun j => restrictLp_toLp hSub (hU j n) (hU j m)
      rw [hSeq]
      exact hV n
    have he : ρ (V m) = V n := tendsto_nhds_unique hlim₁ hlim₂
    have hRepr : ρ (V m) =ᵐ[volume.restrict (centeredCut Ω n)] V m := restrictLp_ae hSub (V m)
    rw [he] at hRepr
    exact hRepr.symm
  have hJet (n : ℕ) : WeakDerivative volume (centeredCut Ω n) (V n) D := by
    let U := centeredCut Ω n
    let hSub : U ⊆ Ω := fun _ hx => hx.1
    let ρ := restrictLp (E := Cartesian →L[ℝ] Cartesian) hSub
    have hLim : Tendsto (fun j => ρ (A j)) atTop (𝓝 (ρ D)) :=
      (ρ.continuous.tendsto D).comp hA
    have hClosed := isClosed_weakH1Jets (F := Cartesian) volume U
    have hLimit : (V n, ρ D) ∈ weakH1Jets volume U := by
      apply hClosed.mem_of_tendsto ((hV n).prodMk_nhds hLim)
      exact Eventually.of_forall fun j => weakDerivative_congr (hWeak j n)
        (hU j n).coeFn_toLp.symm (restrictLp_ae hSub (A j)).symm
    exact weakDerivative_congr hLimit EventuallyEq.rfl (restrictLp_ae hSub D)
  let v := gluedJet fun n => (V n : Cartesian → Cartesian)
  have hvAE (n : ℕ) : v =ᵐ[volume.restrict (centeredCut Ω n)] V n :=
    gluedJet_ae_eq hΩ _ hVCompat n
  have hv (n : ℕ) : MemLp v 2 (volume.restrict (centeredCut Ω n)) :=
    (Lp.memLp (V n)).ae_eq (hvAE n).symm
  refine ⟨v, weakDerivative_of_centeredCuts hΩ fun n =>
    weakDerivative_congr (hJet n) (hvAE n).symm EventuallyEq.rfl, hv, fun n => ?_⟩
  have he : (hv n).toLp v = V n := Lp.ext ((hv n).coeFn_toLp.trans (hvAE n))
  rw [he]
  exact hV n

end

end DropFormation.Manuscript.AppC.Lemma03GlobalCompletion
