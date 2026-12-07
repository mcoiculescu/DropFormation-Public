import DropFormation.Manuscript.AppF.Lemma05BootstrapFields
import DropFormation.Manuscript.AppF.Lemma05LabelJets
import DropFormation.Manuscript.AppF.Lemma05Statement
import DropFormation.Manuscript.AppF.Lemma05StokesPerturbation
import DropFormation.Manuscript.AppF.Lemma05StressPullback

/-!
# Construction of the fixed-cylinder data for Lemma F.5

Given a `Setting L` from `AppF.Lemma05Statement`, `HasHigherGraphTimeRegularity` provides
continuity in `LittleHolder L 10 ν`, giving `FixedCylinderData.heightJets` directly.
Pulling `(u t, π t)` back to the fixed reference tube of `h t₀` via `fiberMap` and applying
`local_stokes_pullback_bound` together with `boundary_comp_contDiff_and_bound` and
`fderivWithin_liftedClosedTube_eq_derivative_value` establishes joint continuity of
`velocityJets`, `pressureAtSection`, and `gradientAtSection`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace DropFormation.Manuscript.AppF.Lemma05FixedCylinder

open ContinuousLinearMap Filter Metric Set
open scoped BigOperators ContDiff Topology

open DropFormation
open DropFormation.Manuscript.AppA.Lemma05ClosedPatchAlgebra
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppC.Prop01GraphChange
open DropFormation.Manuscript.AppF.Lemma05BootstrapFields
open DropFormation.Manuscript.AppF.Lemma05BoundaryJets
open DropFormation.Manuscript.AppF.Lemma05GraphPullbackJets
open DropFormation.Manuscript.AppF.Lemma05LabelJets
open DropFormation.Manuscript.AppF.Lemma05Statement
open DropFormation.Manuscript.AppF.Lemma05StokesPerturbation
open DropFormation.Manuscript.AppF.Lemma05StressPullback (sectionPoint_mem_closedUnitTube)
open DropFormation.Manuscript.AppF.Lemma05TubeAlgebra
open DropFormation.Manuscript.S02.Prop01Balance (sectionPoint)
open DropFormation.Manuscript.S07.Lemma02HolderBridge
open DropFormation.Manuscript.S07.Lemma02Statement
open DropFormation.Manuscript.S08.BootstrapContinuation

noncomputable section

section GeometricHelpers

private theorem phiMap_radialMap {L : ℝ} {h₀ h : AddCircle L → ℝ} (hp₀ : ∀ z, 0 < h₀ z)
    (y : Cartesian) :
    phiMap h₀ h (radialMap (liftCircle L h₀) y) = radialMap (liftCircle L h) y := by
  ext i
  fin_cases i
  · dsimp [phiMap, ratioFn, radialMap]
    rw [← mul_assoc, div_mul_cancel₀ _ (show liftCircle L h₀ (y 2) ≠ 0 from (hp₀ _).ne')]
  · dsimp [phiMap, ratioFn, radialMap]
    rw [← mul_assoc, div_mul_cancel₀ _ (show liftCircle L h₀ (y 2) ≠ 0 from (hp₀ _).ne')]
  · simp [phiMap, radialMap]

private theorem radialMap_mapsTo_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    MapsTo (radialMap (liftCircle L h)) (liftedClosedTube (fun _ : AddCircle L => 1))
      (liftedClosedTube h) := by
  intro y hy
  have hc1 : Continuous (fun _ : AddCircle L => (1 : ℝ)) := continuous_const
  have hp1 : ∀ z : AddCircle L, (0 : ℝ) < 1 := fun _ => zero_lt_one
  have hyLe : y 0 ^ 2 + y 1 ^ 2 - 1 ^ 2 ≤ 0 := by
    have hmem := (mem_liftedClosedTube_iff_definingFunction_le hc1 hp1).1 hy
    change y 0 ^ 2 + y 1 ^ 2 - (liftCircle L (fun _ : AddCircle L => (1 : ℝ)) (y 2)) ^ 2 ≤ 0 at hmem
    simpa [liftCircle] using hmem
  apply (mem_liftedClosedTube_iff_definingFunction_le hc hp).2
  change (liftCircle L h (y 2) * y 0) ^ 2 + (liftCircle L h (y 2) * y 1) ^ 2 -
    liftCircle L h (y 2) ^ 2 ≤ 0
  have hFactor :
      (liftCircle L h (y 2) * y 0) ^ 2 + (liftCircle L h (y 2) * y 1) ^ 2 -
        liftCircle L h (y 2) ^ 2 =
        liftCircle L h (y 2) ^ 2 * (y 0 ^ 2 + y 1 ^ 2 - 1 ^ 2) := by ring
  rw [hFactor]
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hyLe

private theorem radialMap_meridianPoint_mem_liftedTube {L : ℝ} {h : AddCircle L → ℝ}
    (hp : ∀ z, 0 < h z) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r < 1) (z : ℝ) :
    radialMap (liftCircle L h) (meridianPoint r z) ∈ liftedTube h := by
  apply (mem_liftedTube_iff_definingFunction_lt hp).2
  change (liftCircle L h z * r) ^ 2 + (liftCircle L h z * 0) ^ 2 - liftCircle L h z ^ 2 < 0
  have hSq :
      (liftCircle L h z * r) ^ 2 + (liftCircle L h z * 0) ^ 2 - liftCircle L h z ^ 2 =
        liftCircle L h z ^ 2 * (r ^ 2 - 1) := by ring
  rw [hSq]
  have hr2 : r ^ 2 - 1 < 0 := by nlinarith
  exact mul_neg_of_pos_of_neg (sq_pos_of_pos (hp _)) hr2

private theorem radialMap_meridianPoint_mem_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {r : ℝ} (hr₀ : 0 ≤ r) (hr₁ : r ≤ 1) (z : ℝ) :
    radialMap (liftCircle L h) (meridianPoint r z) ∈ liftedClosedTube h := by
  apply (mem_liftedClosedTube_iff_definingFunction_le hc hp).2
  change (liftCircle L h z * r) ^ 2 + (liftCircle L h z * 0) ^ 2 - liftCircle L h z ^ 2 ≤ 0
  have hSq :
      (liftCircle L h z * r) ^ 2 + (liftCircle L h z * 0) ^ 2 - liftCircle L h z ^ 2 =
        liftCircle L h z ^ 2 * (r ^ 2 - 1) := by ring
  rw [hSq]
  have hr2 : r ^ 2 - 1 ≤ 0 := by nlinarith
  exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) hr2

private theorem meridianCurve_contDiff_and_derivs {L ν : ℝ}
    (h₀ : HolderProfile L 10 ν) :
    let φ : ℝ → ℝ → Cartesian := fun r z => radialMap (liftCircle L h₀.val) (meridianPoint r z)
    (∀ r : ℝ, ContDiff ℝ 9 (φ r)) ∧
    (∀ j ≤ 9, ContinuousOn (fun q : ℝ × ℝ => iteratedFDeriv ℝ j (φ q.1) q.2)
      (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  intro φ
  have hh : ContDiff ℝ 9 (liftCircle L h₀.val) := h₀.property.1.of_le (by norm_num)
  let φ0 : ℝ → Cartesian := fun z => WithLp.toLp 2 ![liftCircle L h₀.val z, 0, 0]
  have hφ0 : ContDiff ℝ 9 φ0 := by
    refine ContDiff.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff ?_
    rw [contDiff_pi]
    intro i; fin_cases i
    · exact hh
    · exact contDiff_const
    · exact contDiff_const
  let ψ1 : ℝ → Cartesian := fun z => WithLp.toLp 2 ![0, 0, z]
  have hψ1 : ContDiff ℝ 9 ψ1 := by
    refine ContDiff.comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.contDiff ?_
    rw [contDiff_pi]
    intro i; fin_cases i <;> [exact contDiff_const; exact contDiff_const; exact contDiff_id]
  have hDecomp (r : ℝ) : φ r = r • φ0 + ψ1 := by
    funext z; ext i; fin_cases i <;> simp [φ, φ0, ψ1, radialMap, meridianPoint, mul_comm]
  have hContDiff (r : ℝ) : ContDiff ℝ 9 (φ r) := by
    rw [hDecomp r]
    exact ((contDiff_const (c := r)).smul hφ0).add hψ1
  refine ⟨hContDiff, fun j hj => ?_⟩
  have hAdd (r : ℝ) : iteratedFDeriv ℝ j (φ r) = r • iteratedFDeriv ℝ j φ0 + iteratedFDeriv ℝ j ψ1 := by
    funext z
    let φr : ℝ → Cartesian := fun y => r • φ0 y
    have hφr : ContDiff ℝ 9 φr := (contDiff_const (c := r)).smul hφ0
    have hEq' : φ r = φr + ψ1 := hDecomp r
    rw [hEq', iteratedFDeriv_add (hφr.of_le (by exact_mod_cast hj)) (hψ1.of_le (by exact_mod_cast hj))]
    have hSmul : iteratedFDeriv ℝ j φr = r • iteratedFDeriv ℝ j φ0 := by
      funext y
      exact iteratedFDeriv_const_smul_apply (a := r) (hφ0.contDiffAt.of_le (by exact_mod_cast hj))
    rw [hSmul]
  have hCont0 : Continuous (iteratedFDeriv ℝ j φ0) :=
    hφ0.continuous_iteratedFDeriv (by exact_mod_cast hj)
  have hCont1 : Continuous (iteratedFDeriv ℝ j ψ1) :=
    hψ1.continuous_iteratedFDeriv (by exact_mod_cast hj)
  have hContFull : Continuous (fun q : ℝ × ℝ =>
      q.1 • iteratedFDeriv ℝ j φ0 q.2 + iteratedFDeriv ℝ j ψ1 q.2) :=
    (continuous_fst.smul (hCont0.comp continuous_snd)).add (hCont1.comp continuous_snd)
  exact hContFull.continuousOn.congr fun q _ => congrFun (hAdd q.1) q.2

private theorem iteratedFDeriv_comp_add_right_real {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : ℝ → F) (c : ℝ) :
    ∀ (j : ℕ) (z : ℝ), iteratedFDeriv ℝ j (fun ζ => φ (ζ + c)) z = iteratedFDeriv ℝ j φ (z + c)
  | 0, z => ContinuousMultilinearMap.ext fun _ => by simp [iteratedFDeriv_zero_apply]
  | k + 1, z => by
    rw [iteratedFDeriv_succ_eq_comp_left, iteratedFDeriv_succ_eq_comp_left]
    have hEq : iteratedFDeriv ℝ k (fun y => φ (y + c)) = fun y => iteratedFDeriv ℝ k φ (y + c) :=
      funext (iteratedFDeriv_comp_add_right_real φ c k)
    rw [hEq]
    dsimp only [Function.comp_apply]
    rw [fderiv_comp_add_right c]

private theorem iteratedFDeriv_meridianCurve_periodic {L ν : ℝ} [Fact (0 < L)]
    (h₀ : HolderProfile L 10 ν) (r : ℝ) {j : ℕ} (hj : 1 ≤ j) (hj9 : j ≤ 9) (z : ℝ) :
    iteratedFDeriv ℝ j (fun ζ => radialMap (liftCircle L h₀.val) (meridianPoint r ζ)) (z + L) =
      iteratedFDeriv ℝ j (fun ζ => radialMap (liftCircle L h₀.val) (meridianPoint r ζ)) z := by
  let φ := fun ζ => radialMap (liftCircle L h₀.val) (meridianPoint r ζ)
  have hShift : (fun ζ => φ (ζ + L)) = fun ζ => φ ζ + e2z L 1 := by
    funext ζ; ext i
    fin_cases i <;> simp [φ, radialMap, meridianPoint, liftCircle_periodic h₀.val ζ, e2z]
  have hAddConst : iteratedFDeriv ℝ j (fun ζ => φ ζ + e2z L 1) z = iteratedFDeriv ℝ j φ z := by
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    rw [iteratedFDeriv_succ_eq_comp_right]
    have hFderivAdd : fderiv ℝ (fun ζ => φ ζ + e2z L 1) = fderiv ℝ φ := by
      funext y; exact fderiv_add_const (e2z L 1)
    rw [hFderivAdd]
    exact (iteratedFDeriv_succ_eq_comp_right (𝕜 := ℝ) (f := φ) (n := k) (x := z)).symm
  rw [← iteratedFDeriv_comp_add_right_real φ L j z, hShift, hAddConst]

private theorem exists_meridianCurve_deriv_bound {L ν : ℝ} [Fact (0 < L)]
    (h₀ : HolderProfile L 10 ν) :
    ∃ D_φ ≥ 0, ∀ r ∈ Icc (0 : ℝ) 1, ∀ (j : ℕ), 1 ≤ j → j ≤ 9 → ∀ z : ℝ,
      ‖iteratedFDeriv ℝ j (fun ζ => radialMap (liftCircle L h₀.val) (meridianPoint r ζ)) z‖ ≤ D_φ := by
  have hL : (0 : ℝ) < L := Fact.out
  let φ := fun r ζ => radialMap (liftCircle L h₀.val) (meridianPoint r ζ)
  have hCont := (meridianCurve_contDiff_and_derivs h₀).2
  let K : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 L
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty := ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, hL.le⟩⟩⟩
  have hBd (j : Fin 10) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K, ‖iteratedFDeriv ℝ j.1 (φ p.1) p.2‖ ≤ M := by
    have hCJ : ContinuousOn (fun p : ℝ × ℝ => ‖iteratedFDeriv ℝ j.1 (φ p.1) p.2‖) K :=
      (hCont j.1 (Nat.lt_succ_iff.mp j.2)).norm.mono (prod_mono_right fun _ _ => mem_univ _)
    obtain ⟨pMax, _, hMax⟩ := hK.exists_isMaxOn hKne hCJ
    refine ⟨max 0 ‖iteratedFDeriv ℝ j.1 (φ pMax.1) pMax.2‖, le_max_left _ _, fun p hp => ?_⟩
    exact (hMax hp).trans (le_max_right _ _)
  choose M hMnn hM using hBd
  let D_φ := ∑ j : Fin 10, M j
  refine ⟨D_φ, Finset.sum_nonneg fun j _ => hMnn j, ?_⟩
  intro r hr j hj1 hj9 z
  have hShift : ∃ z₀ ∈ Icc (0 : ℝ) L, ∃ k : ℤ, z = z₀ + (k : ℝ) * L := by
    let w : AddCircle L := (z : AddCircle L)
    let z₀ : ℝ := (AddCircle.equivIco L 0 w : ℝ)
    have hz₀Ico : z₀ ∈ Ico 0 L := by
      simpa [z₀] using (AddCircle.equivIco L 0 w).2
    have hMod : (z₀ : AddCircle L) = (z : AddCircle L) := AddCircle.coe_equivIco (p := L) (a := 0) (y := w)
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hMod)
    refine ⟨z₀, Ico_subset_Icc_self hz₀Ico, k, ?_⟩
    have : z = z₀ + (k : ℝ) * L := by
      have hk' : (k : ℝ) * L = -z₀ + z := by simpa [zsmul_eq_mul] using hk
      linarith
    exact this
  obtain ⟨z₀, hz₀, k, rfl⟩ := hShift
  have hPerInt : ∀ (n : ℤ) (y : ℝ),
      iteratedFDeriv ℝ j (φ r) (y + (n : ℝ) * L) = iteratedFDeriv ℝ j (φ r) y := by
    intro n
    induction n using Int.induction_on with
    | zero => intro y; simp
    | succ m ih =>
      intro y
      calc iteratedFDeriv ℝ j (φ r) (y + ((m + 1 : ℤ) : ℝ) * L)
          = iteratedFDeriv ℝ j (φ r) ((y + (m : ℝ) * L) + L) := by push_cast; ring_nf
        _ = iteratedFDeriv ℝ j (φ r) (y + (m : ℝ) * L) :=
            iteratedFDeriv_meridianCurve_periodic h₀ r hj1 hj9 (y + (m : ℝ) * L)
        _ = iteratedFDeriv ℝ j (φ r) y := ih y
    | pred m ih =>
      intro y
      have h1 := iteratedFDeriv_meridianCurve_periodic h₀ r hj1 hj9 (y - ((m : ℝ) + 1) * L)
      have hEq1 : y - ((m : ℝ) + 1) * L + L = y - (m : ℝ) * L := by ring
      rw [hEq1] at h1
      have hLHS : y + ((-↑m - 1 : ℤ) : ℝ) * L = y - ((m : ℝ) + 1) * L := by
        push_cast; ring
      change iteratedFDeriv ℝ j (φ r) (y + ((-↑m - 1 : ℤ) : ℝ) * L) = iteratedFDeriv ℝ j (φ r) y
      rw [hLHS]
      have hStep : iteratedFDeriv ℝ j (φ r) (y - ((m : ℝ) + 1) * L) =
          iteratedFDeriv ℝ j (φ r) (y - (m : ℝ) * L) := h1.symm
      rw [hStep]
      simpa [sub_eq_add_neg] using ih y
  rw [hPerInt k z₀]
  let jf : Fin 10 := ⟨j, Nat.lt_succ_of_le hj9⟩
  have hLeM : ‖iteratedFDeriv ℝ j (φ r) z₀‖ ≤ M jf := hM jf (r, z₀) ⟨hr, hz₀⟩
  exact hLeM.trans (Finset.single_le_sum (f := M) (fun i _ => hMnn i) (Finset.mem_univ jf))

end GeometricHelpers

section JetHelpers

private theorem iteratedDeriv_proj2_eq {n : ℕ} (f : ℝ → Cartesian)
    (hf : ContDiff ℝ n f) (z : ℝ) :
    iteratedDeriv n (fun ζ => (f ζ) 2) z = ((iteratedFDeriv ℝ n f z) (fun _ => 1)) 2 := by
  let P : Cartesian →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2
  rw [iteratedDeriv_eq_iteratedFDeriv]
  change iteratedFDeriv ℝ n (P ∘ f) z (fun _ => 1) = P (iteratedFDeriv ℝ n f z (fun _ => 1))
  rw [P.iteratedFDeriv_comp_left hf.contDiffAt le_rfl]
  rfl

private theorem norm_iteratedDeriv_proj2_le {n : ℕ} (f : ℝ → Cartesian)
    (hf : ContDiff ℝ n f) (z : ℝ) :
    ‖iteratedDeriv n (fun ζ => (f ζ) 2) z‖ ≤ ‖iteratedFDeriv ℝ n f z‖ := by
  rw [iteratedDeriv_proj2_eq f hf z, Real.norm_eq_abs]
  calc |((iteratedFDeriv ℝ n f z (fun _ => 1)) 2)|
      ≤ ‖iteratedFDeriv ℝ n f z (fun _ => 1)‖ := PiLp.norm_apply_le (iteratedFDeriv ℝ n f z (fun _ => 1)) 2
    _ ≤ ‖iteratedFDeriv ℝ n f z‖ * ∏ _i : Fin n, ‖(1 : ℝ)‖ :=
        (iteratedFDeriv ℝ n f z).le_opNorm _
    _ = ‖iteratedFDeriv ℝ n f z‖ := by simp

private theorem jet_norm_le_closedTubeHolderNorm {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : PeriodicSpace L → F} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (J : ClosedPatchJets (liftedTube h) (liftField L g) k)
    (hVal : EqOn J.value (liftField L g) (liftedClosedTube h))
    {M' : ℕ → ℝ} {H' : ℝ} (hBound : J.HolderBound ν M' H') {j : ℕ} (hj : j ≤ k)
    {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    ‖J.jet j x‖ ≤ closedTubeHolderNorm L h k ν g := by
  have hBud : HolderBudget J ν (closedTubeHolderNorm L h k ν g) := by
    rw [← closedTubeHolderNorm_eq_holderNorm J hVal]
    exact holderBudget_of_holderBound hBound
  obtain ⟨M, H, hB, hSum⟩ := hBud
  have hxCl : x ∈ closure (liftedTube h) := (liftedClosedTube_eq_closure hc hp).symm ▸ hx
  have h1 : ‖J.jet j x‖ ≤ M j := hB.jet_le j hj x hxCl
  have h2 : M j ≤ ∑ i ∈ Finset.range (k + 1), M i :=
    Finset.single_le_sum (f := M)
      (fun i hi => hB.M_nonneg i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  linarith [hB.H_nonneg]

private theorem norm_derivative_value_le_closedTubeHolderNorm {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : PeriodicSpace L → F} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (J : ClosedPatchJets (liftedTube h) (liftField L g) (k + 1))
    (hVal : EqOn J.value (liftField L g) (liftedClosedTube h))
    {M' : ℕ → ℝ} {H' : ℝ} (hBound : J.HolderBound ν M' H')
    {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    ‖J.derivative.value x‖ ≤ closedTubeHolderNorm L h (k + 1) ν g := by
  have h1 : ‖J.derivative.value x‖ = ‖J.jet 1 x‖ := by
    have hV : J.derivative.value x =
        continuousMultilinearCurryFin0 ℝ Cartesian (Cartesian →L[ℝ] F) (J.derivative.jet 0 x) :=
      congrArg (J.derivative.jet 0 x) (Subsingleton.elim (Fin.elim0 : Fin 0 → Cartesian) 0)
    rw [hV, LinearIsometryEquiv.norm_map]
    rw [show J.derivative.jet 0 x =
      (continuousMultilinearCurryRightEquiv' ℝ 0 Cartesian F) (J.jet 1 x) from rfl,
      LinearIsometryEquiv.norm_map]
  rw [h1]
  exact jet_norm_le_closedTubeHolderNorm hc hp J hVal hBound (Nat.succ_le_succ (Nat.zero_le k)) hx

private theorem continuousWithinAt_univ_prod_of_uniform_slice {T X Y : Type*}
    [TopologicalSpace T] [TopologicalSpace X] [PseudoMetricSpace Y]
    {s : Set X} {G : T → X → Y} {t₀ : T} {x₀ : X}
    (_hx₀ : x₀ ∈ s)
    (hSlice : ContinuousWithinAt (fun x => G t₀ x) s x₀)
    (hUnif : ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ x ∈ s, dist (G t x) (G t₀ x) < ε) :
    ContinuousWithinAt (fun p : T × X => G p.1 p.2) (univ ×ˢ s) (t₀, x₀) := by
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have ht := hUnif (ε / 2) hε2
  have hx : ∀ᶠ x in 𝓝[s] x₀, dist (G t₀ x) (G t₀ x₀) < ε / 2 :=
    (Metric.tendsto_nhds.mp hSlice) (ε / 2) hε2
  have hProd : (𝓝 t₀ ×ˢ 𝓝[s] x₀) = 𝓝[univ ×ˢ s] (t₀, x₀) := by
    rw [← nhdsWithin_univ t₀, ← nhdsWithin_prod_eq]
  rw [← hProd]
  filter_upwards [Filter.prod_mem_prod ht hx,
    Filter.prod_mem_prod (Filter.univ_mem : univ ∈ 𝓝 t₀) self_mem_nhdsWithin] with p hdist hmem
  exact lt_of_lt_of_eq
    ((dist_triangle _ (G t₀ p.2) _).trans_lt (add_lt_add (hdist.1 p.2 hmem.2) hdist.2))
    (add_halves ε)

private theorem tendsto_mul_norm_sub_zero {L : ℝ} {D : Set ℝ} {ν : ℝ}
    {valuesHi : ℝ → LittleHolder L 10 ν}
    (hContProfile : Continuous (fun t : D => (valuesHi t.1).val))
    (t₀ : D) (C : ℝ) :
    Tendsto (fun t : D => C * ‖(valuesHi t.1).val - (valuesHi t₀.1).val‖) (𝓝 t₀) (𝓝 0) := by
  have h0 : Tendsto (fun t : D => ‖(valuesHi t.1).val - (valuesHi t₀.1).val‖) (𝓝 t₀) (𝓝 0) := by
    have hD := (hContProfile.continuousAt (x := t₀)).tendsto.dist
      (tendsto_const_nhds (x := (valuesHi t₀.1).val))
    rw [dist_self] at hD
    exact hD.congr fun t => dist_eq_norm _ _
  simpa only [mul_zero] using (tendsto_const_nhds (x := C)).mul h0

end JetHelpers

section ComponentTheorems

private theorem fixedCylinder_velocity_near_bound (hS07 : S07.Lemma02Statement.statement)
    {L : ℝ} [Fact (0 < L)] (S : AppF.Lemma05Statement.Setting L)
    (valuesHi : ℝ → LittleHolder L 10 S.ν)
    (hContProfile : Continuous (fun t : lifespan S.T => (valuesHi t.1).val))
    (hProfileEq : ∀ t : lifespan S.T, (valuesHi t.1).val.val = S.h t.1)
    (t₀ : lifespan S.T) :
    ∃ C_base : ℝ, 0 ≤ C_base ∧
      HasClosedTubeHolder L (valuesHi t₀.1).val.val 9 S.ν (S.u t₀.1) ∧
      ∀ᶠ t : lifespan S.T in 𝓝 t₀,
        (∀ r : Icc (0 : ℝ) 1, ContDiff ℝ 9 (fun z =>
          liftField L (S.u t.1) (radialMap (liftCircle L (S.h t.1)) (meridianPoint r.1 z)) 2)) ∧
        (∀ j ≤ 9, ∀ r : Icc (0 : ℝ) 1, ∀ z : ℝ,
          |iteratedDeriv j (fun ζ =>
            liftField L (S.u t.1) (radialMap (liftCircle L (S.h t.1)) (meridianPoint r.1 ζ)) 2) z -
            iteratedDeriv j (fun ζ =>
            liftField L (S.u t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (meridianPoint r.1 ζ)) 2) z| ≤
            C_base * ‖(valuesHi t.1).val - (valuesHi t₀.1).val‖) := by
  classical
  let h₀ : HolderProfile L 10 S.ν := (valuesHi t₀.1).val
  have hp₀ : ∀ z, 0 < h₀ z := fun z => by
    change 0 < (valuesHi t₀.1).val.val z; rw [hProfileEq t₀]; exact S.positive t₀.1 t₀.2 z
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  obtain ⟨δ_stokes, C_stokes, hδ_pos, hCst_nn, hPert⟩ :=
    local_stokes_pullback_bound hS07 S.hν₀ S.hν₁ h₀ hp₀
  let φ : ℝ → ℝ → Cartesian := fun r z => radialMap (liftCircle L h₀.val) (meridianPoint r z)
  obtain ⟨hφDiff, hφCont⟩ := meridianCurve_contDiff_and_derivs h₀
  obtain ⟨D_φ, hDφ_nn, hDφ⟩ := exists_meridianCurve_deriv_bound h₀
  have hMapsOpen : ∀ r ∈ Ico (0 : ℝ) 1, MapsTo (φ r) univ (liftedTube h₀.val) :=
    fun r hr z _ => radialMap_meridianPoint_mem_liftedTube hp₀ hr.1 hr.2 z
  have hMapsCl : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (φ r) univ (closure (liftedTube h₀.val)) :=
    fun r hr z _ => (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸
      radialMap_meridianPoint_mem_liftedClosedTube hc₀ hp₀ hr.1 hr.2 z
  have hφCD : ∀ r ∈ Icc (0 : ℝ) 1, ContDiff ℝ ((9 : ℕ) : ℕ∞) (φ r) := fun r _ => hφDiff r
  have hSt₀ : ClassicalStokes 1 1 h₀.val (S.u t₀.1) (S.π t₀.1) := by
    convert S.stokes t₀.1 t₀.2 using 2
    exact hProfileEq t₀
  have hSelf := hPert h₀ (by rw [sub_self, norm_zero]; exact hδ_pos.le) hSt₀ hSt₀
  have hu0_9 : HasClosedTubeHolder L h₀.val 9 S.ν (S.u t₀.1) := hSelf.2.2.2.1
  obtain ⟨J_u0, hJu0_val, _, _, _⟩ := hSelf.2.2.2.1
  have hBnd_u0 := boundary_comp_contDiff_and_bound 9 (isOpen_liftedTube hc₀) J_u0 (r₀ := 0)
    zero_lt_one φ hMapsOpen hMapsCl hφCD hφCont
  let C_base : ℝ := boundaryChainFactor 9 D_φ *
    (C_stokes * (1 + closedTubeHolderNorm L h₀.val 9 S.ν (S.u t₀.1) +
      closedTubeHolderNorm L h₀.val 8 S.ν (S.π t₀.1)))
  have hCbase_nn : 0 ≤ C_base := by
    have hbf := boundaryChainFactor_nonneg (k := 9) hDφ_nn
    have hn1 := closedTubeHolderNorm_nonneg (h := h₀.val) (k := 9) (ν := S.ν) (S.u t₀.1)
    have hn2 := closedTubeHolderNorm_nonneg (h := h₀.val) (k := 8) (ν := S.ν) (S.π t₀.1)
    positivity
  refine ⟨C_base, hCbase_nn, hu0_9, ?_⟩
  have hTend := tendsto_mul_norm_sub_zero hContProfile t₀ 1
  simp only [one_mul] at hTend
  filter_upwards [hTend (Iic_mem_nhds hδ_pos)] with t htδ
  let h_t : HolderProfile L 10 S.ν := (valuesHi t.1).val
  have hSt_t : ClassicalStokes 1 1 h_t.val (S.u t.1) (S.π t.1) := by
    convert S.stokes t.1 t.2 using 2
    exact hProfileEq t
  have hRes := hPert h_t htδ hSt_t hSt₀
  let v_t : Velocity L := fun q => S.u t.1 (fiberMap h₀.val h_t.val q)
  have hDiffNorm : closedTubeHolderNorm L h₀.val 9 S.ν (v_t - S.u t₀.1) ≤
      C_stokes * (1 + closedTubeHolderNorm L h₀.val 9 S.ν (S.u t₀.1) +
        closedTubeHolderNorm L h₀.val 8 S.ν (S.π t₀.1)) * ‖h_t - h₀‖ :=
    le_trans (le_add_of_nonneg_right
      (closedTubeHolderNorm_nonneg (h := h₀.val) (k := 8) (ν := S.ν) _)) hRes.2.2.2.2.2.2.2
  obtain ⟨J_v, hJv_val, _, _, _⟩ := hRes.2.1
  obtain ⟨J_dv, hJdv_val, _, _, hBound_dv⟩ := hRes.2.2.2.2.2.1
  have hBnd_v := boundary_comp_contDiff_and_bound 9 (isOpen_liftedTube hc₀) J_v (r₀ := 0)
    zero_lt_one φ hMapsOpen hMapsCl hφCD hφCont
  have hBnd_dv := boundary_comp_contDiff_and_bound 9 (isOpen_liftedTube hc₀) J_dv (r₀ := 0)
    zero_lt_one φ hMapsOpen hMapsCl hφCD hφCont
  have hEqV (r : Icc (0 : ℝ) 1) (ζ : ℝ) :
      J_v.value (φ r.1 ζ) = liftField L (S.u t.1) (radialMap (liftCircle L (S.h t.1)) (meridianPoint r.1 ζ)) := by
    rw [hJv_val (radialMap_meridianPoint_mem_liftedClosedTube hc₀ hp₀ r.2.1 r.2.2 ζ)]
    change S.u t.1 (fiberMap h₀.val h_t.val (periodicProjection L (φ r.1 ζ))) =
      S.u t.1 (periodicProjection L (radialMap (liftCircle L (S.h t.1)) (meridianPoint r.1 ζ)))
    rw [← periodicProjection_phiMap h₀.val h_t.val (φ r.1 ζ)]
    dsimp [φ]
    rw [phiMap_radialMap hp₀, hProfileEq t]
  have hEqU0 (r : Icc (0 : ℝ) 1) (ζ : ℝ) :
      J_u0.value (φ r.1 ζ) =
        liftField L (S.u t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (meridianPoint r.1 ζ)) := by
    rw [hJu0_val (radialMap_meridianPoint_mem_liftedClosedTube hc₀ hp₀ r.2.1 r.2.2 ζ)]
    dsimp [φ]
    rw [hProfileEq t₀]
  have hEqDv (r : Icc (0 : ℝ) 1) (ζ : ℝ) :
      J_dv.value (φ r.1 ζ) =
        liftField L (S.u t.1) (radialMap (liftCircle L (S.h t.1)) (meridianPoint r.1 ζ)) -
          liftField L (S.u t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (meridianPoint r.1 ζ)) := by
    rw [hJdv_val (radialMap_meridianPoint_mem_liftedClosedTube hc₀ hp₀ r.2.1 r.2.2 ζ)]
    change liftField L v_t (φ r.1 ζ) - liftField L (S.u t₀.1) (φ r.1 ζ) = _
    rw [← hJv_val (radialMap_meridianPoint_mem_liftedClosedTube hc₀ hp₀ r.2.1 r.2.2 ζ),
      ← hJu0_val (radialMap_meridianPoint_mem_liftedClosedTube hc₀ hp₀ r.2.1 r.2.2 ζ),
      hEqV r ζ, hEqU0 r ζ]
  have hCDt (r : Icc (0 : ℝ) 1) : ContDiff ℝ 9 (fun ζ =>
      liftField L (S.u t.1) (radialMap (liftCircle L (S.h t.1)) (meridianPoint r.1 ζ)) 2) := by
    have h1 : ContDiff ℝ ((9 : ℕ) : ℕ∞) (fun ζ => J_v.value (φ r.1 ζ)) := hBnd_v.1 r.1 r.2
    have h2 : ContDiff ℝ 9 (fun ζ => (J_v.value (φ r.1 ζ)) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp h1
    have hEq2 : (fun ζ => (J_v.value (φ r.1 ζ)) 2) = fun ζ =>
        liftField L (S.u t.1) (radialMap (liftCircle L (S.h t.1)) (meridianPoint r.1 ζ)) 2 :=
      funext fun ζ => congrArg (fun v : Cartesian => v 2) (hEqV r ζ)
    rwa [← hEq2]
  have hCDu0 (r : Icc (0 : ℝ) 1) : ContDiff ℝ 9 (fun ζ =>
      liftField L (S.u t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (meridianPoint r.1 ζ)) 2) := by
    have h1 : ContDiff ℝ ((9 : ℕ) : ℕ∞) (fun ζ => J_u0.value (φ r.1 ζ)) := hBnd_u0.1 r.1 r.2
    have h2 : ContDiff ℝ 9 (fun ζ => (J_u0.value (φ r.1 ζ)) 2) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).contDiff.comp h1
    have hEq2 : (fun ζ => (J_u0.value (φ r.1 ζ)) 2) = fun ζ =>
        liftField L (S.u t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (meridianPoint r.1 ζ)) 2 :=
      funext fun ζ => congrArg (fun v : Cartesian => v 2) (hEqU0 r ζ)
    rwa [← hEq2]
  refine ⟨hCDt, fun j hj r z => ?_⟩
  have hDiffSub :
      iteratedDeriv j (fun ζ =>
        liftField L (S.u t.1) (radialMap (liftCircle L (S.h t.1)) (meridianPoint r.1 ζ)) 2) z -
      iteratedDeriv j (fun ζ =>
        liftField L (S.u t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (meridianPoint r.1 ζ)) 2) z =
      iteratedDeriv j (fun ζ => (J_dv.value (φ r.1 ζ)) 2) z := by
    have hSubFun :
        (fun ζ => (J_dv.value (φ r.1 ζ)) 2) =
          (fun ζ =>
            liftField L (S.u t.1) (radialMap (liftCircle L (S.h t.1)) (meridianPoint r.1 ζ)) 2 -
            liftField L (S.u t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (meridianPoint r.1 ζ)) 2) := by
      funext ζ; exact congrArg (fun v : Cartesian => v 2) (hEqDv r ζ)
    rw [hSubFun, iteratedDeriv_fun_sub
      ((hCDt r).contDiffAt.of_le (by exact_mod_cast hj))
      ((hCDu0 r).contDiffAt.of_le (by exact_mod_cast hj))]
  rw [hDiffSub, ← Real.norm_eq_abs]
  have hNorm1 :
      ‖iteratedDeriv j (fun ζ => (J_dv.value (φ r.1 ζ)) 2) z‖ ≤
        ‖iteratedFDeriv ℝ j (fun ζ => J_dv.value (φ r.1 ζ)) z‖ :=
    norm_iteratedDeriv_proj2_le (fun ζ => J_dv.value (φ r.1 ζ))
      ((hBnd_dv.1 r.1 r.2).of_le (by exact_mod_cast hj)) z
  let MJ := closedTubeHolderNorm L h₀.val 9 S.ν (v_t - S.u t₀.1)
  have hMJ_nn : 0 ≤ MJ := closedTubeHolderNorm_nonneg (h := h₀.val) (k := 9) (ν := S.ν) _
  have hJetBd : ∀ i ≤ 9, ∀ x ∈ closure (liftedTube h₀.val), ‖J_dv.jet i x‖ ≤ MJ := by
    intro i hi x hx
    have hxCl : x ∈ liftedClosedTube h₀.val := (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸ hx
    exact jet_norm_le_closedTubeHolderNorm hc₀ hp₀ J_dv hJdv_val hBound_dv hi hxCl
  have hChain := hBnd_dv.2.2 D_φ MJ hDφ_nn hMJ_nn hDφ hJetBd r.1 r.2 j hj z
  refine hNorm1.trans (hChain.trans ?_)
  calc boundaryChainFactor 9 D_φ * MJ
      ≤ boundaryChainFactor 9 D_φ *
          (C_stokes * (1 + closedTubeHolderNorm L h₀.val 9 S.ν (S.u t₀.1) +
            closedTubeHolderNorm L h₀.val 8 S.ν (S.π t₀.1)) * ‖h_t - h₀‖) :=
        mul_le_mul_of_nonneg_left hDiffNorm (boundaryChainFactor_nonneg (k := 9) hDφ_nn)
    _ = C_base * ‖h_t - h₀‖ := by dsimp [C_base]; ring

private theorem fixedCylinder_velocity_slice_cont {L : ℝ} [Fact (0 < L)]
    (S : AppF.Lemma05Statement.Setting L)
    (h₀ : HolderProfile L 10 S.ν)
    (t₀ : lifespan S.T) (hEq₀ : h₀.val = S.h t₀.1)
    (hp₀ : ∀ z, 0 < h₀ z) (hc₀ : Continuous h₀.val)
    (hu0_9 : HasClosedTubeHolder L h₀.val 9 S.ν (S.u t₀.1))
    {j : ℕ} (hj : j ≤ 9) :
    Continuous (fun p : Icc (0 : ℝ) 1 × ℝ =>
      iteratedDeriv j (fun ζ =>
        liftField L (S.u t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (meridianPoint p.1.1 ζ)) 2) p.2) := by
  classical
  obtain ⟨J_u0, hJu0_val, _, _, _⟩ := hu0_9
  let φ : ℝ → ℝ → Cartesian := fun r z => radialMap (liftCircle L h₀.val) (meridianPoint r z)
  obtain ⟨hφDiff, hφCont⟩ := meridianCurve_contDiff_and_derivs h₀
  have hMapsOpen : ∀ r ∈ Ico (0 : ℝ) 1, MapsTo (φ r) univ (liftedTube h₀.val) :=
    fun r hr z _ => radialMap_meridianPoint_mem_liftedTube hp₀ hr.1 hr.2 z
  have hMapsCl : ∀ r ∈ Icc (0 : ℝ) 1, MapsTo (φ r) univ (closure (liftedTube h₀.val)) :=
    fun r hr z _ => (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸
      radialMap_meridianPoint_mem_liftedClosedTube hc₀ hp₀ hr.1 hr.2 z
  have hBnd_u0 := boundary_comp_contDiff_and_bound 9 (isOpen_liftedTube hc₀) J_u0 (r₀ := 0)
    zero_lt_one φ hMapsOpen hMapsCl (fun r _ => hφDiff r) hφCont
  have hEval : Continuous (fun T : ContinuousMultilinearMap ℝ (fun _ : Fin j => ℝ) Cartesian =>
      (T (fun _ => 1)) 2) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ) Cartesian (fun _ => 1)).continuous
  let H : ℝ × ℝ → ℝ := fun q =>
    ((iteratedFDeriv ℝ j (fun p => J_u0.value (φ q.1 p)) q.2) (fun _ => 1)) 2
  have hContG0 : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ univ) :=
    Continuous.comp_continuousOn hEval (hBnd_u0.2.1 j hj)
  have hG0Sub : Continuous (fun p : Icc (0 : ℝ) 1 × ℝ => H (p.1.1, p.2)) :=
    hContG0.comp_continuous (g := H) (f := fun p : Icc (0 : ℝ) 1 × ℝ => (p.1.1, p.2))
      ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
      fun p => ⟨p.1.2, mem_univ _⟩
  refine hG0Sub.congr fun p => ?_
  have hEqSlice : (fun ζ => (J_u0.value (φ p.1.1 ζ)) 2) = fun ζ =>
      liftField L (S.u t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (meridianPoint p.1.1 ζ)) 2 := by
    funext ζ
    rw [hJu0_val (radialMap_meridianPoint_mem_liftedClosedTube hc₀ hp₀ p.1.2.1 p.1.2.2 ζ)]
    dsimp [φ]
    rw [hEq₀]
  have hDerivEq :
      ((iteratedFDeriv ℝ j (fun ζ => J_u0.value (φ p.1.1 ζ)) p.2) (fun _ => 1)) 2 =
        iteratedDeriv j (fun ζ => (J_u0.value (φ p.1.1 ζ)) 2) p.2 :=
    (iteratedDeriv_proj2_eq _ ((hBnd_u0.1 p.1.1 p.1.2).of_le (by exact_mod_cast hj)) p.2).symm
  dsimp [H]
  rw [hDerivEq, hEqSlice]

private theorem fixedCylinder_velocityJets_at (hS07 : S07.Lemma02Statement.statement)
    {L : ℝ} [Fact (0 < L)] (S : AppF.Lemma05Statement.Setting L)
    (valuesHi : ℝ → LittleHolder L 10 S.ν)
    (hContProfile : Continuous (fun t : lifespan S.T => (valuesHi t.1).val))
    (hProfileEq : ∀ t : lifespan S.T, (valuesHi t.1).val.val = S.h t.1)
    (t₀ : lifespan S.T) :
    (∀ r : Icc (0 : ℝ) 1, ContDiff ℝ 9 (fun z =>
      liftField L (S.u t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (meridianPoint r.1 z)) 2)) ∧
    (∀ j ≤ 9, ∀ r₀ : Icc (0 : ℝ) 1, ∀ z₀ : ℝ, ContinuousAt
      (fun q : (lifespan S.T × Icc (0 : ℝ) 1) × ℝ =>
        iteratedDeriv j (fun ζ => liftField L (S.u q.1.1.1)
          (radialMap (liftCircle L (S.h q.1.1.1)) (meridianPoint q.1.2.1 ζ)) 2) q.2)
      ((t₀, r₀), z₀)) := by
  classical
  let h₀ : HolderProfile L 10 S.ν := (valuesHi t₀.1).val
  have hp₀ : ∀ z, 0 < h₀ z := fun z => by
    change 0 < (valuesHi t₀.1).val.val z; rw [hProfileEq t₀]; exact S.positive t₀.1 t₀.2 z
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  obtain ⟨C_base, _, hu0_9, hNear⟩ :=
    fixedCylinder_velocity_near_bound hS07 S valuesHi hContProfile hProfileEq t₀
  refine ⟨(hNear.self_of_nhds).1, fun j hj r₀ z₀ => ?_⟩
  have hG0Cont := fixedCylinder_velocity_slice_cont S h₀ t₀ (hProfileEq t₀) hp₀ hc₀ hu0_9 hj
  let F : lifespan S.T → (Icc (0 : ℝ) 1 × ℝ) → ℝ := fun t p =>
    iteratedDeriv j (fun ζ =>
      liftField L (S.u t.1) (radialMap (liftCircle L (S.h t.1)) (meridianPoint p.1.1 ζ)) 2) p.2
  have hUnif : ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ p : Icc (0 : ℝ) 1 × ℝ, dist (F t p) (F t₀ p) < ε := by
    intro ε hε
    have hTend := tendsto_mul_norm_sub_zero hContProfile t₀ C_base
    filter_upwards [hNear, hTend (Iio_mem_nhds hε)] with t ht hSmall p
    rw [Real.dist_eq]
    exact (ht.2 j hj p.1 p.2).trans_lt hSmall
  have hProdAt : ContinuousAt (fun q : lifespan S.T × (Icc (0 : ℝ) 1 × ℝ) => F q.1 q.2)
      (t₀, (r₀, z₀)) := by
    have hCW := continuousWithinAt_univ_prod_of_uniform_slice
      (s := (univ : Set (Icc (0 : ℝ) 1 × ℝ))) (G := F) (t₀ := t₀) (x₀ := (r₀, z₀)) (mem_univ _)
      (hG0Cont.continuousAt.continuousWithinAt)
      (fun ε hε => by filter_upwards [hUnif ε hε] with t ht x _; exact ht x)
    rw [univ_prod_univ, continuousWithinAt_univ] at hCW
    exact hCW
  have hSwap : Continuous (fun q : (lifespan S.T × Icc (0 : ℝ) 1) × ℝ => (q.1.1, (q.1.2, q.2))) :=
    (continuous_fst.comp continuous_fst).prodMk
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd)
  exact ContinuousAt.comp (g := fun q : lifespan S.T × (Icc (0 : ℝ) 1 × ℝ) => F q.1 q.2)
    (f := fun q : (lifespan S.T × Icc (0 : ℝ) 1) × ℝ => (q.1.1, (q.1.2, q.2)))
    hProdAt (hSwap.continuousAt (x := ((t₀, r₀), z₀)))

private theorem fixedCylinder_pressureAtSection (hS07 : S07.Lemma02Statement.statement)
    {L : ℝ} [Fact (0 < L)] (S : AppF.Lemma05Statement.Setting L)
    (valuesHi : ℝ → LittleHolder L 10 S.ν)
    (hContProfile : Continuous (fun t : lifespan S.T => (valuesHi t.1).val))
    (hProfileEq : ∀ t : lifespan S.T, (valuesHi t.1).val.val = S.h t.1) :
    ContinuousOn (fun q : lifespan S.T × Transverse =>
      liftField L (S.π q.1) (radialMap (liftCircle L (S.h q.1)) (sectionPoint q.2 0)))
      (univ ×ˢ Metric.closedBall (0 : Transverse) 1) := by
  classical
  let D : Set ℝ := lifespan S.T
  let U₁ : Set Cartesian := liftedClosedTube (fun _ : AddCircle L => 1)
  have hSecMem : ∀ q ∈ Metric.closedBall (0 : Transverse) 1, sectionPoint q 0 ∈ U₁ :=
    fun _ hq => sectionPoint_mem_closedUnitTube 0 hq
  have hSecCont : Continuous (fun q : Transverse => sectionPoint q 0) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous
    · exact continuous_const
  intro ⟨t₀, q₀⟩ hMem
  have hq₀ : q₀ ∈ Metric.closedBall (0 : Transverse) 1 := hMem.2
  let h₀ : HolderProfile L 10 S.ν := (valuesHi t₀.1).val
  have hp₀ : ∀ z, 0 < h₀ z := fun z => by
    change 0 < (valuesHi t₀.1).val.val z; rw [hProfileEq t₀]; exact S.positive t₀.1 t₀.2 z
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  obtain ⟨δ_stokes, C_stokes, hδ_pos, hCst_nn, hPert⟩ :=
    local_stokes_pullback_bound hS07 S.hν₀ S.hν₁ h₀ hp₀
  have hSt₀ : ClassicalStokes 1 1 h₀.val (S.u t₀.1) (S.π t₀.1) := by
    convert S.stokes t₀.1 t₀.2 using 2
    exact hProfileEq t₀
  have hSelf := hPert h₀ (by rw [sub_self, norm_zero]; exact hδ_pos.le) hSt₀ hSt₀
  obtain ⟨J_p0, hJp0_val, _, _, _⟩ := hSelf.2.2.2.2.1
  let R₀ : Cartesian → Cartesian := radialMap (liftCircle L h₀.val)
  have hR0Maps : MapsTo (fun q : Transverse => R₀ (sectionPoint q 0))
      (Metric.closedBall (0 : Transverse) 1) (closure (liftedTube h₀.val)) := fun q hq =>
    (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸
      radialMap_mapsTo_liftedClosedTube hc₀ hp₀ (hSecMem q hq)
  have hR0Cont : Continuous (fun q : Transverse => R₀ (sectionPoint q 0)) :=
    (contDiff_radialMap h₀.property.1).continuous.comp hSecCont
  have hSliceCont : ContinuousWithinAt
      (fun q : Transverse =>
        liftField L (S.π t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (sectionPoint q 0)))
      (Metric.closedBall (0 : Transverse) 1) q₀ := by
    have hC := ((closedPatchJets_value_continuousOn J_p0).comp hR0Cont.continuousOn hR0Maps).continuousWithinAt hq₀
    have hS : liftCircle L (S.h t₀.1) = liftCircle L h₀.val := congrArg (liftCircle L) (hProfileEq t₀).symm
    refine hC.congr (fun q hq => ?_) ?_
    · change liftField L (S.π t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (sectionPoint q 0)) =
        J_p0.value (R₀ (sectionPoint q 0))
      rw [hS]
      exact (hJp0_val (radialMap_mapsTo_liftedClosedTube hc₀ hp₀ (hSecMem q hq))).symm
    · change liftField L (S.π t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (sectionPoint q₀ 0)) =
        J_p0.value (R₀ (sectionPoint q₀ 0))
      rw [hS]
      exact (hJp0_val (radialMap_mapsTo_liftedClosedTube hc₀ hp₀ (hSecMem q₀ hq₀))).symm
  let C_p : ℝ := C_stokes * (1 + closedTubeHolderNorm L h₀.val 9 S.ν (S.u t₀.1) +
    closedTubeHolderNorm L h₀.val 8 S.ν (S.π t₀.1))
  refine continuousWithinAt_univ_prod_of_uniform_slice
    (G := fun (t : D) (q : Transverse) =>
      liftField L (S.π t.1) (radialMap (liftCircle L (S.h t.1)) (sectionPoint q 0)))
    hq₀ hSliceCont fun ε hε => ?_
  have hTend := tendsto_mul_norm_sub_zero hContProfile t₀ C_p
  have hTendNorm := tendsto_mul_norm_sub_zero hContProfile t₀ 1
  simp only [one_mul] at hTendNorm
  filter_upwards [hTendNorm (Iic_mem_nhds hδ_pos), hTend (Iio_mem_nhds hε)] with t htδ hSmall q hq
  let h_t : HolderProfile L 10 S.ν := (valuesHi t.1).val
  have hSt_t : ClassicalStokes 1 1 h_t.val (S.u t.1) (S.π t.1) := by
    convert S.stokes t.1 t.2 using 2
    exact hProfileEq t
  have hRes := hPert h_t htδ hSt_t hSt₀
  let qField_t : Pressure L := fun r => S.π t.1 (fiberMap h₀.val h_t.val r)
  have hdq_8 := hRes.2.2.2.2.2.2.1
  have hQEq : liftField L (S.π t.1) (radialMap (liftCircle L (S.h t.1)) (sectionPoint q 0)) =
      liftField L qField_t (R₀ (sectionPoint q 0)) := by
    change S.π t.1 (periodicProjection L (radialMap (liftCircle L (S.h t.1)) (sectionPoint q 0))) =
      S.π t.1 (fiberMap h₀.val h_t.val (periodicProjection L (R₀ (sectionPoint q 0))))
    rw [← periodicProjection_phiMap h₀.val h_t.val (R₀ (sectionPoint q 0))]
    dsimp [R₀]; rw [phiMap_radialMap hp₀, hProfileEq t]
  have hQ0Eq : liftField L (S.π t₀.1) (radialMap (liftCircle L (S.h t₀.1)) (sectionPoint q 0)) =
      liftField L (S.π t₀.1) (R₀ (sectionPoint q 0)) := by
    dsimp [R₀]; rw [hProfileEq t₀]
  rw [Real.dist_eq, hQEq, hQ0Eq]
  have hSub : liftField L qField_t (R₀ (sectionPoint q 0)) -
      liftField L (S.π t₀.1) (R₀ (sectionPoint q 0)) =
      liftField L (qField_t - S.π t₀.1) (R₀ (sectionPoint q 0)) := rfl
  rw [← Real.norm_eq_abs, hSub]
  have hPt := norm_liftField_le_closedTubeHolderNorm hc₀ hp₀ hdq_8
    (radialMap_mapsTo_liftedClosedTube hc₀ hp₀ (hSecMem q hq))
  have hNormLe : closedTubeHolderNorm L h₀.val 8 S.ν (qField_t - S.π t₀.1) ≤ C_p * ‖h_t - h₀‖ :=
    (le_add_of_nonneg_left
      (closedTubeHolderNorm_nonneg (h := h₀.val) (k := 9) (ν := S.ν) _)).trans
      hRes.2.2.2.2.2.2.2
  exact (hPt.trans hNormLe).trans_lt hSmall

private theorem fixedCylinder_gradientAtSection (hS07 : S07.Lemma02Statement.statement)
    {L : ℝ} [Fact (0 < L)] (S : AppF.Lemma05Statement.Setting L)
    (valuesHi : ℝ → LittleHolder L 10 S.ν)
    (hContProfile : Continuous (fun t : lifespan S.T => (valuesHi t.1).val))
    (hProfileEq : ∀ t : lifespan S.T, (valuesHi t.1).val.val = S.h t.1) :
    ContinuousOn (fun q : lifespan S.T × Transverse =>
      fderivWithin ℝ (liftField L (S.u q.1) ∘ radialMap (liftCircle L (S.h q.1)))
        (liftedClosedTube (fun _ : AddCircle L => 1)) (sectionPoint q.2 0))
      (univ ×ˢ Metric.closedBall (0 : Transverse) 1) := by
  classical
  let D : Set ℝ := lifespan S.T
  let U₁ : Set Cartesian := liftedClosedTube (fun _ : AddCircle L => 1)
  have hUniqueU₁ : UniqueDiffOn ℝ U₁ :=
    uniqueDiffOn_liftedClosedTube continuous_const (fun _ => zero_lt_one)
      (contDiff_const.differentiable one_ne_zero)
  have hSecMem : ∀ q ∈ Metric.closedBall (0 : Transverse) 1, sectionPoint q 0 ∈ U₁ :=
    fun _ hq => sectionPoint_mem_closedUnitTube 0 hq
  have hSecCont : Continuous (fun q : Transverse => sectionPoint q 0) := by
    refine (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.continuous.comp ?_
    refine continuous_pi fun i => ?_
    fin_cases i
    · exact (EuclideanSpace.proj (0 : Fin 2)).continuous
    · exact (EuclideanSpace.proj (1 : Fin 2)).continuous
    · exact continuous_const
  intro ⟨t₀, q₀⟩ hMem
  have hq₀ : q₀ ∈ Metric.closedBall (0 : Transverse) 1 := hMem.2
  let h₀ : HolderProfile L 10 S.ν := (valuesHi t₀.1).val
  have hp₀ : ∀ z, 0 < h₀ z := fun z => by
    change 0 < (valuesHi t₀.1).val.val z; rw [hProfileEq t₀]; exact S.positive t₀.1 t₀.2 z
  have hc₀ : Continuous h₀.val := continuous_coinduced_dom.mpr h₀.property.1.continuous
  have hUnique₀ : UniqueDiffOn ℝ (liftedClosedTube h₀.val) :=
    uniqueDiffOn_liftedClosedTube hc₀ hp₀ ((h₀.property.1.of_le (by norm_num)).differentiable one_ne_zero)
  obtain ⟨δ_stokes, C_stokes, hδ_pos, hCst_nn, hPert⟩ :=
    local_stokes_pullback_bound hS07 S.hν₀ S.hν₁ h₀ hp₀
  have hSt₀ : ClassicalStokes 1 1 h₀.val (S.u t₀.1) (S.π t₀.1) := by
    convert S.stokes t₀.1 t₀.2 using 2
    exact hProfileEq t₀
  have hSelf := hPert h₀ (by rw [sub_self, norm_zero]; exact hδ_pos.le) hSt₀ hSt₀
  have hu0_9 : HasClosedTubeHolder L h₀.val 9 S.ν (S.u t₀.1) := hSelf.2.2.2.1
  obtain ⟨J_u0, hJu0_val, _, _, _⟩ := hSelf.2.2.2.1
  let R₀ : Cartesian → Cartesian := radialMap (liftCircle L h₀.val)
  have hR0Diff : ContDiff ℝ 10 R₀ := contDiff_radialMap h₀.property.1
  have hR0Maps : MapsTo (fun q : Transverse => R₀ (sectionPoint q 0))
      (Metric.closedBall (0 : Transverse) 1) (closure (liftedTube h₀.val)) := fun q hq =>
    (liftedClosedTube_eq_closure hc₀ hp₀).symm ▸
      radialMap_mapsTo_liftedClosedTube hc₀ hp₀ (hSecMem q hq)
  have hR0Cont : Continuous (fun q : Transverse => R₀ (sectionPoint q 0)) :=
    hR0Diff.continuous.comp hSecCont
  have hDR0Cont : Continuous (fun q : Transverse => fderiv ℝ R₀ (sectionPoint q 0)) :=
    (hR0Diff.continuous_fderiv (by norm_num)).comp hSecCont
  have hCompGrad : ∀ (t : D) {v_t : Velocity L}
      (hEqV : v_t = fun q => S.u t.1 (fiberMap h₀.val (valuesHi t.1).val.val q))
      (J_v : ClosedPatchJets (liftedTube h₀.val) (liftField L v_t) 9)
      (hJv_val : EqOn J_v.value (liftField L v_t) (liftedClosedTube h₀.val)),
      ∀ q ∈ Metric.closedBall (0 : Transverse) 1,
        fderivWithin ℝ (liftField L (S.u t.1) ∘ radialMap (liftCircle L (S.h t.1)))
          U₁ (sectionPoint q 0) =
          (J_v.derivative.value (R₀ (sectionPoint q 0))).comp (fderiv ℝ R₀ (sectionPoint q 0)) := by
    intro t v_t hEqV J_v hJv_val q hq
    have hy₁ : sectionPoint q 0 ∈ U₁ := hSecMem q hq
    have hxCl : R₀ (sectionPoint q 0) ∈ liftedClosedTube h₀.val :=
      radialMap_mapsTo_liftedClosedTube hc₀ hp₀ hy₁
    have hFunEq : liftField L (S.u t.1) ∘ radialMap (liftCircle L (S.h t.1)) =
        liftField L v_t ∘ R₀ := by
      funext y
      rw [hEqV]
      change S.u t.1 (periodicProjection L (radialMap (liftCircle L (S.h t.1)) y)) =
        S.u t.1 (fiberMap h₀.val (valuesHi t.1).val.val (periodicProjection L (R₀ y)))
      rw [← periodicProjection_phiMap h₀.val (valuesHi t.1).val.val (R₀ y)]
      dsimp [R₀]
      rw [phiMap_radialMap hp₀, hProfileEq t]
    have hVCont1 : ContDiffOn ℝ 1 (liftField L v_t) (liftedClosedTube h₀.val) :=
      contDiffOn_one_of_closedPatchJets hc₀ (h₀.property.1.of_le (by norm_num)) hp₀
        (by omega : 0 < 9) J_v hJv_val
    have hVDeriv : HasFDerivWithinAt (liftField L v_t)
        (J_v.derivative.value (R₀ (sectionPoint q 0))) (liftedClosedTube h₀.val)
        (R₀ (sectionPoint q 0)) := by
      have hDiffAt := (hVCont1.differentiableOn one_ne_zero _ hxCl)
      rw [← fderivWithin_liftedClosedTube_eq_derivative_value hc₀
        (h₀.property.1.of_le (by norm_num)) hp₀ J_v hJv_val hxCl]
      exact hDiffAt.hasFDerivWithinAt
    have hRDeriv : HasFDerivWithinAt R₀ (fderiv ℝ R₀ (sectionPoint q 0)) U₁ (sectionPoint q 0) :=
      ((hR0Diff.differentiable (by norm_num)) (sectionPoint q 0)).hasFDerivAt.hasFDerivWithinAt
    have hCompDeriv := hVDeriv.comp (sectionPoint q 0) hRDeriv
      (radialMap_mapsTo_liftedClosedTube hc₀ hp₀)
    rw [hFunEq]
    exact hCompDeriv.fderivWithin (hUniqueU₁ (sectionPoint q 0) hy₁)
  have hU0Formula (q : Transverse) (hq : q ∈ Metric.closedBall (0 : Transverse) 1) :
      fderivWithin ℝ (liftField L (S.u t₀.1) ∘ radialMap (liftCircle L (S.h t₀.1)))
        U₁ (sectionPoint q 0) =
        (J_u0.derivative.value (R₀ (sectionPoint q 0))).comp (fderiv ℝ R₀ (sectionPoint q 0)) := by
    refine hCompGrad t₀ ?_ J_u0 hJu0_val q hq
    funext r; change S.u t₀.1 r = S.u t₀.1 (fiberMap h₀.val h₀.val r)
    dsimp [fiberMap, ratioFn]; rw [div_self (hp₀ _).ne', one_smul]
  have hSliceCont : ContinuousWithinAt
      (fun q : Transverse =>
        fderivWithin ℝ (liftField L (S.u t₀.1) ∘ radialMap (liftCircle L (S.h t₀.1)))
          U₁ (sectionPoint q 0))
      (Metric.closedBall (0 : Transverse) 1) q₀ := by
    have hJCont : ContinuousOn
        (fun q : Transverse =>
          (J_u0.derivative.value (R₀ (sectionPoint q 0))).comp (fderiv ℝ R₀ (sectionPoint q 0)))
        (Metric.closedBall (0 : Transverse) 1) :=
      ((closedPatchJets_value_continuousOn J_u0.derivative).comp hR0Cont.continuousOn hR0Maps).clm_comp
        hDR0Cont.continuousOn
    exact (hJCont q₀ hq₀).congr hU0Formula (hU0Formula q₀ hq₀)
  have hBallComp : IsCompact (Metric.closedBall (0 : Transverse) 1) := isCompact_closedBall 0 1
  have hBallNe : (Metric.closedBall (0 : Transverse) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  obtain ⟨qMax, _, hqMax⟩ := hBallComp.exists_isMaxOn hBallNe (hDR0Cont.norm.continuousOn)
  let D_R0 : ℝ := max 0 ‖fderiv ℝ R₀ (sectionPoint qMax 0)‖
  have hDR0_nn : 0 ≤ D_R0 := le_max_left _ _
  have hDR0_bd : ∀ q ∈ Metric.closedBall (0 : Transverse) 1,
      ‖fderiv ℝ R₀ (sectionPoint q 0)‖ ≤ D_R0 :=
    fun q hq => (hqMax hq).trans (le_max_right _ _)
  let C_g : ℝ := D_R0 * (C_stokes * (1 + closedTubeHolderNorm L h₀.val 9 S.ν (S.u t₀.1) +
    closedTubeHolderNorm L h₀.val 8 S.ν (S.π t₀.1)))
  refine continuousWithinAt_univ_prod_of_uniform_slice
    (G := fun (t : D) (q : Transverse) =>
      fderivWithin ℝ (liftField L (S.u t.1) ∘ radialMap (liftCircle L (S.h t.1))) U₁ (sectionPoint q 0))
    hq₀ hSliceCont fun ε hε => ?_
  have hTend := tendsto_mul_norm_sub_zero hContProfile t₀ C_g
  have hTendNorm := tendsto_mul_norm_sub_zero hContProfile t₀ 1
  simp only [one_mul] at hTendNorm
  filter_upwards [hTendNorm (Iic_mem_nhds hδ_pos), hTend (Iio_mem_nhds hε)] with t htδ hSmall q hq
  let h_t : HolderProfile L 10 S.ν := (valuesHi t.1).val
  have hSt_t : ClassicalStokes 1 1 h_t.val (S.u t.1) (S.π t.1) := by
    convert S.stokes t.1 t.2 using 2
    exact hProfileEq t
  have hRes := hPert h_t htδ hSt_t hSt₀
  let v_t : Velocity L := fun r => S.u t.1 (fiberMap h₀.val h_t.val r)
  have hv_9 : HasClosedTubeHolder L h₀.val 9 S.ν v_t := hRes.2.1
  have hdv_9 : HasClosedTubeHolder L h₀.val 9 S.ν (v_t - S.u t₀.1) := hRes.2.2.2.2.2.1
  obtain ⟨J_v, hJv_val, _, _, _⟩ := hv_9
  obtain ⟨J_dv, hJdv_val, _, _, hBound_dv⟩ := hdv_9
  have htFormula := hCompGrad t rfl J_v hJv_val q hq
  rw [dist_eq_norm, htFormula, hU0Formula q hq]
  have hxCl : R₀ (sectionPoint q 0) ∈ liftedClosedTube h₀.val :=
    radialMap_mapsTo_liftedClosedTube hc₀ hp₀ (hSecMem q hq)
  have hDerSub :
      J_v.derivative.value (R₀ (sectionPoint q 0)) -
        J_u0.derivative.value (R₀ (sectionPoint q 0)) =
        J_dv.derivative.value (R₀ (sectionPoint q 0)) := by
    have hContV := contDiffOn_one_of_closedPatchJets hc₀ (h₀.property.1.of_le (by norm_num))
      hp₀ (by omega : 0 < 9) J_v hJv_val
    have hContU0 := contDiffOn_one_of_closedPatchJets hc₀ (h₀.property.1.of_le (by norm_num))
      hp₀ (by omega : 0 < 9) J_u0 hJu0_val
    have hDiffV := (hContV.differentiableOn one_ne_zero _ hxCl).hasFDerivWithinAt
    have hDiffU0 := (hContU0.differentiableOn one_ne_zero _ hxCl).hasFDerivWithinAt
    rw [fderivWithin_liftedClosedTube_eq_derivative_value hc₀ (h₀.property.1.of_le (by norm_num))
        hp₀ J_v hJv_val hxCl] at hDiffV
    rw [fderivWithin_liftedClosedTube_eq_derivative_value hc₀ (h₀.property.1.of_le (by norm_num))
        hp₀ J_u0 hJu0_val hxCl] at hDiffU0
    have hSubD := hDiffV.sub hDiffU0
    have hFunSub : liftField L v_t - liftField L (S.u t₀.1) = liftField L (v_t - S.u t₀.1) := rfl
    rw [hFunSub] at hSubD
    rw [← hSubD.fderivWithin (hUnique₀ _ hxCl)]
    exact fderivWithin_liftedClosedTube_eq_derivative_value hc₀ (h₀.property.1.of_le (by norm_num))
      hp₀ J_dv hJdv_val hxCl
  have hCompSub :
      (J_v.derivative.value (R₀ (sectionPoint q 0))).comp (fderiv ℝ R₀ (sectionPoint q 0)) -
        (J_u0.derivative.value (R₀ (sectionPoint q 0))).comp (fderiv ℝ R₀ (sectionPoint q 0)) =
        (J_dv.derivative.value (R₀ (sectionPoint q 0))).comp (fderiv ℝ R₀ (sectionPoint q 0)) := by
    ext w; simp [← hDerSub]
  rw [hCompSub]
  have hOp :
      ‖(J_dv.derivative.value (R₀ (sectionPoint q 0))).comp (fderiv ℝ R₀ (sectionPoint q 0))‖ ≤
        ‖J_dv.derivative.value (R₀ (sectionPoint q 0))‖ * ‖fderiv ℝ R₀ (sectionPoint q 0)‖ :=
    opNorm_comp_le _ _
  have hJdvBd := norm_derivative_value_le_closedTubeHolderNorm hc₀ hp₀ J_dv hJdv_val hBound_dv hxCl
  have hDiffNorm : closedTubeHolderNorm L h₀.val 9 S.ν (v_t - S.u t₀.1) ≤
      C_stokes * (1 + closedTubeHolderNorm L h₀.val 9 S.ν (S.u t₀.1) +
        closedTubeHolderNorm L h₀.val 8 S.ν (S.π t₀.1)) * ‖h_t - h₀‖ :=
    (le_add_of_nonneg_right
      (closedTubeHolderNorm_nonneg (h := h₀.val) (k := 8) (ν := S.ν) _)).trans
      hRes.2.2.2.2.2.2.2
  have hMul : closedTubeHolderNorm L h₀.val 9 S.ν (v_t - S.u t₀.1) * D_R0 ≤ C_g * ‖h_t - h₀‖ := by
    calc closedTubeHolderNorm L h₀.val 9 S.ν (v_t - S.u t₀.1) * D_R0
        ≤ (C_stokes * (1 + closedTubeHolderNorm L h₀.val 9 S.ν (S.u t₀.1) +
            closedTubeHolderNorm L h₀.val 8 S.ν (S.π t₀.1)) * ‖h_t - h₀‖) * D_R0 :=
          mul_le_mul_of_nonneg_right hDiffNorm hDR0_nn
      _ = C_g * ‖h_t - h₀‖ := by dsimp [C_g]; ring
  exact (hOp.trans (mul_le_mul hJdvBd (hDR0_bd q hq) (norm_nonneg _)
    (closedTubeHolderNorm_nonneg (h := h₀.val) (k := 9) (ν := S.ν) _))).trans_lt
    (hMul.trans_lt hSmall)

end ComponentTheorems

/-- Construct `FixedCylinderData` on `lifespan S.T` directly from `Setting L` using
`S07.Lemma02Statement.statement`. -/
theorem fixedCylinderData_of_setting (hS07 : S07.Lemma02Statement.statement)
    {L : ℝ} [Fact (0 < L)] (S : AppF.Lemma05Statement.Setting L) :
    FixedCylinderData (lifespan S.T) S.h S.u S.π := by
  classical
  let D : Set ℝ := lifespan S.T
  obtain ⟨valuesHi, _, _, hHiCont, _, _, hHiEq, _⟩ := S.regularity
  have hHeightJets : JointSpatialJets 10 (fun (t : D) => liftCircle L (S.h t)) := by
    have hJ : JointSpatialJets 10 (fun (t : D) => liftCircle L (valuesHi t.1)) :=
      jointSpatialJets_littleHolder (continuousOn_iff_continuous_domRestrict.mp hHiCont)
    have hFun : (fun (t : D) => liftCircle L (valuesHi t.1)) =
        fun (t : D) => liftCircle L (S.h t.1) := by
      funext t z
      have hEqT : (fun w => valuesHi t.1 w) = S.h t.1 := (hHiEq t.1 t.2).1
      simp [liftCircle, hEqT]
    rwa [hFun] at hJ
  have hContProfile : Continuous (fun t : D => (valuesHi t.1).val) :=
    continuous_subtype_val.comp (continuousOn_iff_continuous_domRestrict.mp hHiCont)
  have hProfileEq : ∀ t : D, (valuesHi t.1).val.val = S.h t.1 := fun t => (hHiEq t.1 t.2).1
  have hVelocityJets : JointSpatialJets 9 (fun (p : D × Icc (0 : ℝ) 1) z =>
      liftField L (S.u p.1) (radialMap (liftCircle L (S.h p.1)) (meridianPoint p.2 z)) 2) :=
    ⟨fun p => (fixedCylinder_velocityJets_at hS07 S valuesHi hContProfile hProfileEq p.1).1 p.2,
     fun j hj => continuous_iff_continuousAt.mpr fun ⟨⟨t₀, r₀⟩, z₀⟩ =>
       (fixedCylinder_velocityJets_at hS07 S valuesHi hContProfile hProfileEq t₀).2 j hj r₀ z₀⟩
  exact ⟨S.positive, S.stokes, hHeightJets, hVelocityJets,
    fixedCylinder_pressureAtSection hS07 S valuesHi hContProfile hProfileEq,
    fixedCylinder_gradientAtSection hS07 S valuesHi hContProfile hProfileEq⟩

end

end DropFormation.Manuscript.AppF.Lemma05FixedCylinder