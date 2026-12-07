import DropFormation.Manuscript.AppB.Lemma01Estimate
import DropFormation.Manuscript.AppB.Lemma01GraphSlabInverse
import DropFormation.Manuscript.AppB.Lemma01ProfileExtension
import DropFormation.Manuscript.AppB.ScreenedPressureSlab
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The axial derivative bounds supplied by the closed Hölder norm

On a real interval, evaluating a jet on the unit directions gives the
ordinary iterated derivative. The first two such bounds control the Piola
and side charts used in the slab estimate.
-/

namespace DropFormation.Manuscript.AppB.Lemma01ProfileHolder

open Filter MeasureTheory Set
open AppA.Lemma02ZeroTrace AppA.Lemma03LocalMollify
open Lemma01Estimate (jetSup_nonneg)
open Lemma01GraphSlabInverse Lemma01ProfileExtension
open ScreenedPressureSlab (transversePart unitSlab)
open scoped BigOperators Topology

theorem holderSeminorm_nonneg_of_bound {U : Set ℝ} {h : ℝ → ℝ} {k : ℕ}
    {J : ClosedPatchJets U h k} {β H : ℝ} {M : ℕ → ℝ} (hJ : J.HolderBound β M H) :
    0 ≤ J.holderSeminorm β := by
  have hBdd : BddAbove (J.highestQuotients β) := by
    refine ⟨H, ?_⟩
    rintro _ ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) β)).mpr (hJ.increment_le x hx y hy hxy)
  unfold ClosedPatchJets.holderSeminorm
  by_cases hNonempty : (J.highestQuotients β).Nonempty
  · obtain ⟨q, hx, hx', hy, hy', hxy, rfl⟩ := hNonempty
    exact (div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)).trans
      (le_csSup hBdd ⟨hx, hx', hy, hy', hxy, rfl⟩)
  · rw [not_nonempty_iff_eq_empty.mp hNonempty, Real.sSup_empty]

theorem abs_iteratedDeriv_le_holderNorm {U : Set ℝ} {h : ℝ → ℝ} {k : ℕ}
    {J : ClosedPatchJets U h k} {β H : ℝ} {M : ℕ → ℝ} (hJ : J.HolderBound β M H)
    {j : ℕ} (hj : j ≤ k) {x : ℝ} (hx : x ∈ U) :
    |iteratedDeriv j h x| ≤ J.holderNorm β := by
  have hEval : |iteratedDeriv j h x| ≤ ‖J.jet j x‖ := by
    rw [iteratedDeriv_eq_iteratedFDeriv, ← iteratedFDerivWithin_of_isOpen j J.isOpen hx, ← J.agree j hj hx]
    simpa [Real.norm_eq_abs] using (J.jet j x).le_opNorm (fun _ => (1 : ℝ))
  have hBound : BddAbove ((fun z => ‖J.jet j z‖) '' closure U) := by
    refine ⟨M j, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hJ.jet_le j hj z hz
  have hSup : ‖J.jet j x‖ ≤ J.jetSup j := le_csSup hBound (mem_image_of_mem _ (subset_closure hx))
  have hSum : J.jetSup j ≤ ∑ i ∈ Finset.range (k + 1), J.jetSup i :=
    Finset.single_le_sum (fun i _ => jetSup_nonneg J i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  exact (hEval.trans hSup).trans (hSum.trans (le_add_of_nonneg_right (holderSeminorm_nonneg_of_bound hJ)))

theorem axial_derivatives_le_of_holderNorm {U : Set ℝ} {h : ℝ → ℝ} {k : ℕ}
    {J : ClosedPatchJets U h k} {β H K : ℝ} {M : ℕ → ℝ} (hk : 2 ≤ k)
    (hJ : J.HolderBound β M H) (hNorm : J.holderNorm β ≤ K) {x : ℝ} (hx : x ∈ U) :
    |deriv h x| ≤ K ∧ |deriv (deriv h) x| ≤ K := by
  have hOne := (abs_iteratedDeriv_le_holderNorm hJ (le_trans (by norm_num : 1 ≤ 2) hk) hx).trans hNorm
  have hTwo := (abs_iteratedDeriv_le_holderNorm hJ hk hx).trans hNorm
  have hIterated₂ : iteratedDeriv 2 h = deriv (deriv h) := by
    simpa only [iteratedDeriv_one] using (iteratedDeriv_succ (n := 1) (f := h))
  exact ⟨by simpa only [iteratedDeriv_one] using hOne, by simpa only [hIterated₂] using hTwo⟩

/-- The slab chart uses a positive extension with the same interior derivative bounds. -/
theorem exists_bounded_positive_profileExtension {h : ℝ → ℝ} {k : ℕ} {β H K : ℝ} {M : ℕ → ℝ}
    {J : ClosedPatchJets (Ioo (-1 : ℝ) 1) h k} (hk : 2 ≤ k)
    (hJ : J.HolderBound β M H) (hNorm : J.holderNorm β ≤ K)
    (hHeight : ∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) :
    ∃ hExt : ℝ → ℝ, ContDiff ℝ 2 hExt ∧ (∀ z, 0 < hExt z) ∧
      EqOn hExt h (Ioo (-1) 1) ∧ unitSlab hExt 1 = unitSlab h 1 ∧
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ hExt z ∧ hExt z ≤ 11 / 10) ∧
      (∀ z ∈ Ioo (-1 : ℝ) 1, |deriv hExt z| ≤ K ∧ |deriv (deriv hExt) z| ≤ K) := by
  obtain ⟨hExt, hReg, hPos, hEqual, _, _⟩ := exists_positive_contDiff_two_extension_of_closedPatchJets
    J (by norm_num) hk (show (0 : ℝ) < 9 / 10 by norm_num) (fun z hz => (hHeight z hz).1)
  have hSlab : unitSlab hExt 1 = unitSlab h 1 := by
    ext x
    change (|x 2| < 1 ∧ ‖transversePart x‖ < hExt (x 2)) ↔ (|x 2| < 1 ∧ ‖transversePart x‖ < h (x 2))
    constructor <;> rintro ⟨hx, hr⟩
    · exact ⟨hx, by simpa only [hEqual (abs_lt.mp hx)] using hr⟩
    · exact ⟨hx, by simpa only [hEqual (abs_lt.mp hx)] using hr⟩
  have hFirst : EqOn (deriv hExt) (deriv h) (Ioo (-1) 1) := by
    intro z hz
    have hNbhd : ∀ᶠ y in 𝓝 z, y ∈ Ioo (-1 : ℝ) 1 := isOpen_Ioo.mem_nhds hz
    have hNear : hExt =ᶠ[𝓝 z] h := hNbhd.mono fun _ hx => hEqual hx
    exact hNear.deriv_eq
  have hSecond : EqOn (deriv (deriv hExt)) (deriv (deriv h)) (Ioo (-1) 1) := by
    intro z hz
    have hNbhd : ∀ᶠ y in 𝓝 z, y ∈ Ioo (-1 : ℝ) 1 := isOpen_Ioo.mem_nhds hz
    have hNear : deriv hExt =ᶠ[𝓝 z] deriv h := hNbhd.mono fun _ hx => hFirst hx
    exact hNear.deriv_eq
  refine ⟨hExt, hReg, hPos, hEqual, hSlab, ?_, ?_⟩
  · intro z hz
    rw [hEqual hz]
    exact hHeight z hz
  · intro z hz
    rw [hFirst hz, hSecond hz]
    exact axial_derivatives_le_of_holderNorm hk hJ hNorm hz

/-- The uniform first Korn estimate depends on the local profile jets alone. -/
theorem exists_uniform_firstKorn_for_closedProfile (K : ℝ) (hK : 0 ≤ K) :
    ∃ C > 0, ∀ {h : ℝ → ℝ} {k : ℕ} {β H : ℝ} {M : ℕ → ℝ},
      ∀ J : ClosedPatchJets (Ioo (-1 : ℝ) 1) h k, 2 ≤ k → J.HolderBound β M H → J.holderNorm β ≤ K →
      (∀ z ∈ Ioo (-1 : ℝ) 1, (9 / 10 : ℝ) ≤ h z ∧ h z ≤ 11 / 10) →
      ∀ {W : Cartesian → Cartesian} {D : Cartesian → Cartesian →L[ℝ] Cartesian},
        WeakDerivative volume (unitSlab h 1) W D →
      ∀ (hW : MemLp W 2 (volume.restrict (unitSlab h 1))) (hD : MemLp D 2 (volume.restrict (unitSlab h 1))),
        ‖hW.toLp W‖ + ‖hD.toLp D‖ ≤ C * (‖strainLp (unitSlab h 1) (hD.toLp D)‖ + ‖hW.toLp W‖) := by
  obtain ⟨C, hC, hFirst⟩ := exists_uniform_firstKorn_graphSlab K hK
  refine ⟨C, hC, ?_⟩
  intro h k β H M J hk hJ hNorm hHeight
  obtain ⟨hExt, hReg, hPos, _, hSlab, hBounds, hDeriv⟩ := exists_bounded_positive_profileExtension hk hJ hNorm hHeight
  have hKorn := @hFirst hExt hReg hPos hBounds (fun z hz => (hDeriv z hz).1) (fun z hz => (hDeriv z hz).2)
  rwa [hSlab] at hKorn

end DropFormation.Manuscript.AppB.Lemma01ProfileHolder
