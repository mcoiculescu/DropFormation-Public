import DropFormation.Definitions.TubeGeometryLemmas
import DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
import DropFormation.Manuscript.AppA.Lemma01PeriodicMeanField
import DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
import DropFormation.Manuscript.AppA.Lemma05Statement
import DropFormation.Manuscript.AppB.Lemma01Estimate
import DropFormation.Manuscript.S07.Lemma02ActualPeriodicWeakInverse
import DropFormation.Manuscript.S07.Lemma02ClassicalWeak
import DropFormation.Manuscript.S07.Lemma02Statement
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Hölder and L² bridges for Lemma 7.2

Bridges between the closed-tube and wall Hölder definitions of
`S07.Lemma02Statement`, the `HolderData`/`HolderBudget` predicates of
`AppA.Lemma05Statement`, and the quotient `L²` load spaces of
`S07.Lemma02ActualPeriodicWeakInverse`.
-/

namespace DropFormation.Manuscript.S07.Lemma02HolderBridge

open MeasureTheory Metric Set
open scoped BigOperators Classical ENNReal InnerProductSpace Topology

open DropFormation.Manuscript.AppA.Lemma01JetIdentity
open DropFormation.Manuscript.AppA.Lemma01PeriodicFullInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicGraph
open DropFormation.Manuscript.AppA.Lemma01PeriodicH1Graph
open DropFormation.Manuscript.AppA.Lemma01PeriodicInverse
open DropFormation.Manuscript.AppA.Lemma01PeriodicMeanField
open DropFormation.Manuscript.AppA.Lemma01Periodization
open DropFormation.Manuscript.AppA.Lemma01ZeroTraceGraph
open DropFormation.Manuscript.AppA.Lemma03PhysicalGradient
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppB.Lemma01OrthogonalAction
open DropFormation.Manuscript.AppC.Lemma02Stress
open DropFormation.Manuscript.AppC.Prop01GraphBoundary
open DropFormation.Manuscript.AppC.Prop01GraphSurfaceMeasure
open DropFormation.Manuscript.S07.Lemma02ActualPeriodicWeakInverse
open DropFormation.Manuscript.S07.Lemma02ClassicalWeak
open DropFormation.Manuscript.S07.Lemma02PeriodicAveraging
open DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalAveraging
open DropFormation.Manuscript.S07.Lemma02PeriodicOrthogonalFields
open DropFormation.Manuscript.S07.Lemma02PeriodicPhysicalWeakTraction
open DropFormation.Manuscript.S07.Lemma02PeriodicStrain
open DropFormation.Manuscript.S07.Lemma02PeriodicTractionLoad
open DropFormation.Manuscript.S07.Lemma02PeriodicWallMeasure
open DropFormation.Manuscript.S07.Lemma02PeriodicWallPolar
open DropFormation.Manuscript.S07.Lemma02PeriodicWallRadialTrace
open DropFormation.Manuscript.S07.Lemma02PeriodicWeakTraction
open DropFormation.Manuscript.S07.Lemma02Statement

noncomputable section

section Geometry

/-- The lifted closed tube equals the closure of the open lifted tube. -/
theorem liftedClosedTube_eq_closure {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) :
    liftedClosedTube h = closure (liftedTube h) := by
  refine Subset.antisymm ?_ ?_
  · intro x hx
    have hxLe : x 0 ^ 2 + x 1 ^ 2 ≤ liftCircle L h (x 2) ^ 2 :=
      sub_nonpos.mp ((mem_liftedClosedTube_iff_definingFunction_le hc hp).1 hx)
    let γ : ℝ → Cartesian := fun t ↦ WithLp.toLp 2 ![t * x 0, t * x 1, x 2]
    have hγCont : Continuous γ := by
      apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp
      apply continuous_pi
      intro i
      fin_cases i
      · exact continuous_id.mul continuous_const
      · exact continuous_id.mul continuous_const
      · exact continuous_const
    have hγMaps : MapsTo γ (Ioo (0 : ℝ) 1) (liftedTube h) := by
      intro t ht
      apply (mem_liftedTube_iff_definingFunction_lt hp).2
      change (t * x 0) ^ 2 + (t * x 1) ^ 2 - liftCircle L h (x 2) ^ 2 < 0
      have hSq : (t * x 0) ^ 2 + (t * x 1) ^ 2 = t ^ 2 * (x 0 ^ 2 + x 1 ^ 2) := by ring
      rw [hSq, sub_neg]
      have ht₁ : t ^ 2 < 1 := pow_lt_one₀ ht.1.le ht.2 two_ne_zero
      exact (mul_le_mul_of_nonneg_left hxLe (sq_nonneg t)).trans_lt
        (mul_lt_of_lt_one_left (sq_pos_of_pos (hp _)) ht₁)
    have h1 : (1 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo zero_ne_one]
      exact ⟨zero_le_one, le_rfl⟩
    have hLim : γ 1 ∈ closure (liftedTube h) := hγMaps.closure hγCont h1
    have hEq : γ 1 = x := by
      ext i
      fin_cases i <;> simp [γ]
    rwa [hEq] at hLim
  · exact closure_minimal (fun _ hx ↦ subset_closure hx)
      (isClosed_closure.preimage (continuous_periodicProjection L))

/-- Axial shifts preserve `liftedTube h`. -/
theorem liftedTube_axial_shift {L : ℝ} {h : AddCircle L → ℝ} (n : ℤ) :
    (fun x : Cartesian ↦ x + WithLp.toLp 2 ![0, 0, n • L]) ⁻¹' liftedTube h = liftedTube h := by
  ext x
  change periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L]) ∈ tube h ↔
    periodicProjection L x ∈ tube h
  have hProj : periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L]) = periodicProjection L x := by
    apply Prod.ext
    · ext i
      fin_cases i <;> simp [periodicProjection]
    · change ((x 2 + n • L : ℝ) : AddCircle L) = (x 2 : AddCircle L)
      exact QuotientAddGroup.eq.mpr ⟨-n, by simp [zsmul_eq_mul]⟩
  rw [hProj]

theorem continuousOn_liftedClosedTube_of_hasClosedTubeHolder {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : PeriodicSpace L → F} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (hg : HasClosedTubeHolder L h k ν g) :
    ContinuousOn (liftField L g) (liftedClosedTube h) := by
  obtain ⟨J, hVal, _⟩ := hg
  rw [liftedClosedTube_eq_closure hc hp]
  have hC : ContinuousOn J.value (closure (liftedTube h)) :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 0 ↦ Cartesian) F Fin.elim0).continuous.comp_continuousOn
      (J.continuous 0 (Nat.zero_le _))
  exact hC.congr fun x hx ↦ (hVal ((liftedClosedTube_eq_closure hc hp).symm ▸ hx)).symm

end Geometry

section ClosedPatchJetsLemmas

private theorem jetSup_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (j : ℕ) : 0 ≤ J.jetSup j := by
  unfold ClosedPatchJets.jetSup
  by_cases hB : BddAbove ((fun x ↦ ‖J.jet j x‖) '' closure U)
  · by_cases hU : (closure U).Nonempty
    · obtain ⟨x, hx⟩ := hU
      exact (norm_nonneg _).trans (le_csSup hB (mem_image_of_mem _ hx))
    · simp [not_nonempty_iff_eq_empty.mp hU]
  · rw [Real.sSup_of_not_bddAbove hB]

private theorem holderSeminorm_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (ν : ℝ) : 0 ≤ J.holderSeminorm ν := by
  unfold ClosedPatchJets.holderSeminorm
  by_cases hB : BddAbove (J.highestQuotients ν)
  · by_cases hNE : (J.highestQuotients ν).Nonempty
    · obtain ⟨q, x, hx, y, hy, hxy, rfl⟩ := hNE
      have hq₀ : 0 ≤ ‖J.jet k x - J.jet k y‖ / dist x y ^ ν :=
        div_nonneg (norm_nonneg _) (Real.rpow_nonneg dist_nonneg _)
      exact hq₀.trans (le_csSup hB ⟨x, hx, y, hy, hxy, rfl⟩)
    · rw [not_nonempty_iff_eq_empty.mp hNE, Real.sSup_empty]
  · rw [Real.sSup_of_not_bddAbove hB]

theorem holderNorm_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (J : ClosedPatchJets U f k) (ν : ℝ) : 0 ≤ J.holderNorm ν :=
  add_nonneg (Finset.sum_nonneg fun j _ ↦ jetSup_nonneg J j) (holderSeminorm_nonneg J ν)

/-- Any `ClosedPatchJets` with `HolderBound` satisfies `HolderBudget` with its own
`holderNorm`. -/
theorem holderBudget_of_holderBound {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    {J : ClosedPatchJets U f k} {ν H : ℝ} {M : ℕ → ℝ} (hJ : J.HolderBound ν M H) :
    HolderBudget J ν (J.holderNorm ν) := by
  refine ⟨J.jetSup, J.holderSeminorm ν,
    ⟨fun j _ ↦ jetSup_nonneg J j, holderSeminorm_nonneg J ν, ?_, ?_⟩, le_rfl⟩
  · intro j hj x hx
    have hBdd : BddAbove ((fun y ↦ ‖J.jet j y‖) '' closure U) :=
      ⟨M j, by rintro _ ⟨y, hy, rfl⟩; exact hJ.jet_le j hj y hy⟩
    exact le_csSup hBdd (mem_image_of_mem _ hx)
  · intro x hx y hy hxy
    have hBdd : BddAbove (J.highestQuotients ν) := by
      refine ⟨H, ?_⟩
      rintro _ ⟨x', hx', y', hy', hxy', rfl⟩
      exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy') ν)).mpr
        (hJ.increment_le x' hx' y' hy' hxy')
    have hMem : ‖J.jet k x - J.jet k y‖ / dist x y ^ ν ∈ J.highestQuotients ν :=
      ⟨x, hx, y, hy, hxy, rfl⟩
    exact (div_le_iff₀ (Real.rpow_pos_of_pos (dist_pos.mpr hxy) ν)).mp (le_csSup hBdd hMem)

/-- Any two `ClosedPatchJets` of the same function on an open patch `U` agree on `closure U`. -/
theorem closedPatchJets_jet_eqOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (J₁ J₂ : ClosedPatchJets U f k) {j : ℕ} (hj : j ≤ k) :
    EqOn (J₁.jet j) (J₂.jet j) (closure U) := by
  have hU : EqOn (J₁.jet j) (J₂.jet j) U := fun x hx ↦
    (J₁.agree j hj hx).trans (J₂.agree j hj hx).symm
  intro x hx
  have hNeBot : (𝓝[U] x).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hT1 : Filter.Tendsto (J₁.jet j) (𝓝[U] x) (𝓝 (J₁.jet j x)) :=
    ((J₁.continuous j hj) x hx).mono_left (nhdsWithin_mono x subset_closure)
  have hT2 : Filter.Tendsto (J₂.jet j) (𝓝[U] x) (𝓝 (J₂.jet j x)) :=
    ((J₂.continuous j hj) x hx).mono_left (nhdsWithin_mono x subset_closure)
  exact tendsto_nhds_unique_of_eventuallyEq hT1 hT2
    (Filter.eventually_of_mem self_mem_nhdsWithin fun y hy ↦ hU hy)

theorem closedPatchJets_holderNorm_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (J₁ J₂ : ClosedPatchJets U f k) (ν : ℝ) :
    J₁.holderNorm ν = J₂.holderNorm ν := by
  have hSup (j : ℕ) (hj : j ≤ k) : J₁.jetSup j = J₂.jetSup j := by
    unfold ClosedPatchJets.jetSup
    congr 1
    exact image_congr fun x hx ↦ congrArg norm (closedPatchJets_jet_eqOn J₁ J₂ hj hx)
  have hSem : J₁.holderSeminorm ν = J₂.holderSeminorm ν := by
    unfold ClosedPatchJets.holderSeminorm ClosedPatchJets.highestQuotients
    congr 1
    ext q
    constructor
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      refine ⟨x, hx, y, hy, hxy, ?_⟩
      rw [closedPatchJets_jet_eqOn J₁ J₂ le_rfl hx, closedPatchJets_jet_eqOn J₁ J₂ le_rfl hy]
    · rintro ⟨x, hx, y, hy, hxy, rfl⟩
      refine ⟨x, hx, y, hy, hxy, ?_⟩
      rw [closedPatchJets_jet_eqOn J₁ J₂ le_rfl hx, closedPatchJets_jet_eqOn J₁ J₂ le_rfl hy]
  unfold ClosedPatchJets.holderNorm
  rw [Finset.sum_congr rfl fun j hj ↦ hSup j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), hSem]

/-- Constructing `ClosedPatchJets` on `ℝ` with `HolderBudget` from periodic `ContDiff ℝ (k+1)` data. -/
theorem exists_holderBudget_of_periodic_contDiffSucc {L ν : ℝ} (hL : 0 < L)
    (hν₀ : 0 ≤ ν) (hν₁ : ν ≤ 1) (k : ℕ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f) (hPer : Function.Periodic f L) :
    ∃ (J : ClosedPatchJets (univ : Set ℝ) f k) (K : ℝ), HolderBudget J ν K := by
  let J : ClosedPatchJets (univ : Set ℝ) f k :=
    { isOpen := isOpen_univ
      contDiffOn := (hf.of_le (by exact_mod_cast Nat.le_succ k)).contDiffOn
      jet := fun j ↦ iteratedFDeriv ℝ j f
      agree := fun j _ x _ ↦ congrFun iteratedFDerivWithin_univ.symm x
      continuous := fun j hj ↦
        (hf.continuous_iteratedFDeriv (by exact_mod_cast hj.trans (Nat.le_succ k))).continuousOn }
  have hPerDeriv (j : ℕ) : Function.Periodic (iteratedFDeriv ℝ j f) L := by
    intro x
    have hShift : (fun y ↦ f (L + y)) = f := funext fun y ↦ by rw [add_comm]; exact hPer y
    have hEq := congrFun (congrArg (iteratedFDeriv ℝ j) hShift) x
    rw [iteratedFDeriv_comp_add_left, add_comm] at hEq
    exact hEq
  have hBd (j : ℕ) (hj : j ≤ k + 1) :
      ∃ M : ℝ, 0 ≤ M ∧ ∀ x : ℝ, ‖iteratedFDeriv ℝ j f x‖ ≤ M := by
    have hCont : Continuous (iteratedFDeriv ℝ j f) :=
      hf.continuous_iteratedFDeriv (by exact_mod_cast hj)
    obtain ⟨M, hM⟩ := ((hPerDeriv j).isBounded_of_continuous hL.ne' hCont).exists_norm_le
    refine ⟨max M 0, le_max_right _ _, fun x ↦ (hM _ (mem_range_self x)).trans (le_max_left _ _)⟩
  choose M hM₀ hM using fun j : Fin (k + 2) ↦ hBd j (Nat.lt_succ_iff.mp j.isLt)
  let M' (j : ℕ) : ℝ := if hj : j ≤ k + 1 then M ⟨j, Nat.lt_succ_iff.mpr hj⟩ else 0
  have hM'₀ (j : ℕ) : 0 ≤ M' j := by
    by_cases hj : j ≤ k + 1
    · simp only [M', hj, ↓reduceDIte]; exact hM₀ _
    · simp only [M', hj, ↓reduceDIte, le_rfl]
  have hM' (j : ℕ) (hj : j ≤ k + 1) (x : ℝ) : ‖iteratedFDeriv ℝ j f x‖ ≤ M' j := by
    simp only [M', hj, ↓reduceDIte]
    exact hM ⟨j, Nat.lt_succ_iff.mpr hj⟩ x
  let H : ℝ := max (M' (k + 1)) (2 * M' k)
  have hH₀ : 0 ≤ H := le_max_of_le_left (hM'₀ (k + 1))
  have hDiffK : Differentiable ℝ (iteratedFDeriv ℝ k f) :=
    hf.differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self k)
  have hSlope (x : ℝ) : ‖fderiv ℝ (iteratedFDeriv ℝ k f) x‖ ≤ M' (k + 1) := by
    have hNorm : ‖fderiv ℝ (iteratedFDeriv ℝ k f) x‖ = ‖iteratedFDeriv ℝ (k + 1) f x‖ := by
      rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply, LinearIsometryEquiv.norm_map]
    rw [hNorm]
    exact hM' (k + 1) le_rfl x
  have hInc : ∀ x ∈ closure (univ : Set ℝ), ∀ y ∈ closure (univ : Set ℝ),
      x ≠ y → ‖J.jet k x - J.jet k y‖ ≤ H * dist x y ^ ν := by
    intro x _ y _ _
    change ‖iteratedFDeriv ℝ k f x - iteratedFDeriv ℝ k f y‖ ≤ H * dist x y ^ ν
    by_cases hd : dist x y ≤ 1
    · have hmv := convex_univ.norm_image_sub_le_of_norm_fderiv_le
        (fun z _ ↦ hDiffK z) (fun z _ ↦ hSlope z) (mem_univ y) (mem_univ x)
      rw [← dist_eq_norm x y] at hmv
      have hpow : dist x y ≤ dist x y ^ ν := by
        rcases eq_or_lt_of_le (dist_nonneg (x := x) (y := y)) with h0 | hpos
        · rw [← h0]; exact Real.rpow_nonneg (le_refl 0) _
        · simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hpos hd hν₁
      exact hmv.trans (mul_le_mul (le_max_left _ _) hpow dist_nonneg hH₀)
    · have h1 : 1 ≤ dist x y ^ ν := Real.one_le_rpow (le_of_not_ge hd) hν₀
      have h2 := (norm_sub_le _ _).trans (add_le_add (hM' k (Nat.le_succ k) x)
        (hM' k (Nat.le_succ k) y))
      calc
        _ ≤ 2 * M' k := by linarith
        _ ≤ H * 1 := by rw [mul_one]; exact le_max_right _ _
        _ ≤ H * dist x y ^ ν := mul_le_mul_of_nonneg_left h1 hH₀
  have hBound : J.HolderBound ν M' H :=
    ⟨fun j _ ↦ hM'₀ j, hH₀, fun j hj x _ ↦ hM' j (Nat.le_succ_of_le hj) x, hInc⟩
  exact ⟨J, (∑ j ∈ Finset.range (k + 1), M' j) + H,
    M', H, hBound, le_rfl⟩

theorem closedTubeHolderNorm_nonneg {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : PeriodicSpace L → F) :
    0 ≤ closedTubeHolderNorm L h k ν g := by
  unfold closedTubeHolderNorm
  by_cases hNE : ({r : ℝ | ∃ J : ClosedPatchJets (liftedTube h) (liftField L g) k,
      EqOn J.value (liftField L g) (liftedClosedTube h) ∧ r = J.holderNorm ν}).Nonempty
  · apply le_csInf hNE
    rintro _ ⟨J, _, rfl⟩
    exact holderNorm_nonneg J ν
  · rw [not_nonempty_iff_eq_empty.mp hNE, Real.sInf_empty]

theorem closedTubeHolderNorm_eq_holderNorm {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : PeriodicSpace L → F} (J : ClosedPatchJets (liftedTube h) (liftField L g) k)
    (hVal : EqOn J.value (liftField L g) (liftedClosedTube h)) :
    J.holderNorm ν = closedTubeHolderNorm L h k ν g := by
  apply le_antisymm
  · refine le_csInf ⟨J.holderNorm ν, J, hVal, rfl⟩ ?_
    rintro _ ⟨J', _, rfl⟩
    rw [closedPatchJets_holderNorm_eq J J' ν]
  · exact csInf_le ⟨0, by rintro _ ⟨J', _, rfl⟩; exact holderNorm_nonneg J' ν⟩ ⟨J, hVal, rfl⟩

theorem holderData_of_hasClosedTubeHolder {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : PeriodicSpace L → F} (hg : HasClosedTubeHolder L h k ν g) :
    HolderData (liftedTube h) (liftField L g) k ν (closedTubeHolderNorm L h k ν g) := by
  obtain ⟨J, hVal, M, H, hBound⟩ := hg
  rw [← closedTubeHolderNorm_eq_holderNorm J hVal]
  exact ⟨J, holderBudget_of_holderBound hBound⟩

theorem closedTubeHolderNorm_le_of_holderData {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : PeriodicSpace L → F} (J : ClosedPatchJets (liftedTube h) (liftField L g) k)
    (hVal : EqOn J.value (liftField L g) (liftedClosedTube h)) {B : ℝ}
    (hB : HolderBudget J ν B) :
    closedTubeHolderNorm L h k ν g ≤ B := by
  rw [← closedTubeHolderNorm_eq_holderNorm J hVal]
  obtain ⟨M, H, hBound, hSum⟩ := hB
  exact hBound.holderNorm_le.trans hSum

/-- Pointwise bound on `‖liftField L g x‖` by `closedTubeHolderNorm`. -/
theorem norm_liftField_le_closedTubeHolderNorm {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : PeriodicSpace L → F} (hc : Continuous h) (hp : ∀ z, 0 < h z)
    (hg : HasClosedTubeHolder L h k ν g) {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    ‖liftField L g x‖ ≤ closedTubeHolderNorm L h k ν g := by
  obtain ⟨J, hVal, M, H, hBound⟩ := hg
  have hBud := holderBudget_of_holderBound hBound
  obtain ⟨M', H', hB', hSum⟩ := hBud
  have h1 : ‖liftField L g x‖ = ‖J.jet 0 x Fin.elim0‖ := by
    rw [← hVal hx]; rfl
  have h2 : ‖J.jet 0 x Fin.elim0‖ ≤ ‖J.jet 0 x‖ := by
    simpa only [Fin.prod_univ_zero, mul_one] using (J.jet 0 x).le_opNorm Fin.elim0
  have hxCl : x ∈ closure (liftedTube h) := (liftedClosedTube_eq_closure hc hp).symm ▸ hx
  have h3 : ‖J.jet 0 x‖ ≤ M' 0 := hB'.jet_le 0 (Nat.zero_le k) x hxCl
  have h4 : M' 0 ≤ (∑ j ∈ Finset.range (k + 1), M' j) + H' := by
    have hS := Finset.single_le_sum (fun j hj ↦ hB'.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    linarith [hB'.H_nonneg]
  rw [← closedTubeHolderNorm_eq_holderNorm J hVal]
  exact h1.trans_le (h2.trans (h3.trans (h4.trans hSum)))

/-- `closedPatchJets` for a linear isometry composed on the left. -/
def compLeftClosedPatchJets {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {f : E → F} {k : ℕ} (T : F →L[ℝ] G) (_hT : ∀ x, ‖T x‖ ≤ ‖x‖)
    (J : ClosedPatchJets U f k) : ClosedPatchJets U (T ∘ f) k where
  isOpen := J.isOpen
  contDiffOn := T.contDiff.comp_contDiffOn J.contDiffOn
  jet j x := T.compContinuousMultilinearMap (J.jet j x)
  agree := by
    intro j hj x hx
    change T.compContinuousMultilinearMap (J.jet j x) =
      iteratedFDerivWithin ℝ j (T ∘ f) U x
    rw [J.agree j hj hx, T.iteratedFDerivWithin_comp_left ((J.contDiffOn.of_le (by exact_mod_cast hj)) x hx)
      J.isOpen.uniqueDiffOn hx le_rfl]
  continuous := fun j hj ↦ by
    let Lcomp : SpatialJet E F j →ₗ[ℝ] SpatialJet E G j :=
      { toFun := fun S ↦ T.compContinuousMultilinearMap S
        map_add' := fun S₁ S₂ ↦ by ext m; simp
        map_smul' := fun c S ↦ by ext m; simp }
    have hCont : Continuous (Lcomp.mkContinuous ‖T‖ fun S ↦ by
        exact (T.norm_compContinuousMultilinearMap_le S).trans (by rw [mul_comm])) :=
      (Lcomp.mkContinuous ‖T‖ _).continuous
    exact hCont.comp_continuousOn (J.continuous j hj)

theorem holderBudget_compLeftClosedPatchJets {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set E} {f : E → F} {k : ℕ} (T : F →L[ℝ] G) (hT : ‖T‖ ≤ 1)
    {J : ClosedPatchJets U f k} {ν B : ℝ} (hJ : HolderBudget J ν B) :
    HolderBudget (compLeftClosedPatchJets T (fun x ↦ (T.le_opNorm x).trans
      (mul_le_of_le_one_left (norm_nonneg _) hT)) J) ν B := by
  obtain ⟨M, H, hBound, hSum⟩ := hJ
  refine ⟨M, H, ⟨hBound.M_nonneg, hBound.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro j hj x hx
    change ‖T.compContinuousMultilinearMap (J.jet j x)‖ ≤ M j
    exact (T.norm_compContinuousMultilinearMap_le (J.jet j x)).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hT).trans (hBound.jet_le j hj x hx))
  · intro x hx y hy hxy
    change ‖T.compContinuousMultilinearMap (J.jet k x) -
      T.compContinuousMultilinearMap (J.jet k y)‖ ≤ H * dist x y ^ ν
    have hSub : T.compContinuousMultilinearMap (J.jet k x) -
        T.compContinuousMultilinearMap (J.jet k y) =
        T.compContinuousMultilinearMap (J.jet k x - J.jet k y) := by
      ext m; simp [ContinuousLinearMap.compContinuousMultilinearMap_coe]
    rw [hSub]
    exact (T.norm_compContinuousMultilinearMap_le _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) hT).trans (hBound.increment_le x hx y hy hxy))

/-- `ClosedPatchJets` for a sum of two functions on the same open patch. -/
def addClosedPatchJets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F} {k : ℕ}
    (Jf : ClosedPatchJets U f k) (Jg : ClosedPatchJets U g k) :
    ClosedPatchJets U (f + g) k where
  isOpen := Jf.isOpen
  contDiffOn := Jf.contDiffOn.add Jg.contDiffOn
  jet j x := Jf.jet j x + Jg.jet j x
  agree := by
    intro j hj x hx
    change Jf.jet j x + Jg.jet j x = iteratedFDerivWithin ℝ j (f + g) U x
    rw [Jf.agree j hj hx, Jg.agree j hj hx,
      iteratedFDerivWithin_add_apply (Jf.contDiffOn.of_le (by exact_mod_cast hj) x hx)
        (Jg.contDiffOn.of_le (by exact_mod_cast hj) x hx) Jf.isOpen.uniqueDiffOn hx]
  continuous := fun j hj ↦ (Jf.continuous j hj).add (Jg.continuous j hj)

theorem holderBudget_addClosedPatchJets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f g : E → F} {k : ℕ}
    {Jf : ClosedPatchJets U f k} {Jg : ClosedPatchJets U g k} {ν Bf Bg : ℝ}
    (hf : HolderBudget Jf ν Bf) (hg : HolderBudget Jg ν Bg) :
    HolderBudget (addClosedPatchJets Jf Jg) ν (Bf + Bg) := by
  obtain ⟨Mf, Hf, hBf, hSf⟩ := hf
  obtain ⟨Mg, Hg, hBg, hSg⟩ := hg
  refine ⟨fun j ↦ Mf j + Mg j, Hf + Hg,
    ⟨fun j hj ↦ add_nonneg (hBf.M_nonneg j hj) (hBg.M_nonneg j hj),
      add_nonneg hBf.H_nonneg hBg.H_nonneg, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    exact (norm_add_le _ _).trans (add_le_add (hBf.jet_le j hj x hx) (hBg.jet_le j hj x hx))
  · intro x hx y hy hxy
    have hEq : (Jf.jet k x + Jg.jet k x) - (Jf.jet k y + Jg.jet k y) =
        (Jf.jet k x - Jf.jet k y) + (Jg.jet k x - Jg.jet k y) := by abel
    change ‖(Jf.jet k x + Jg.jet k x) - (Jf.jet k y + Jg.jet k y)‖ ≤ _
    rw [hEq]
    calc
      _ ≤ ‖Jf.jet k x - Jf.jet k y‖ + ‖Jg.jet k x - Jg.jet k y‖ := norm_add_le _ _
      _ ≤ Hf * dist x y ^ ν + Hg * dist x y ^ ν :=
        add_le_add (hBf.increment_le x hx y hy hxy) (hBg.increment_le x hx y hy hxy)
      _ = (Hf + Hg) * dist x y ^ ν := (add_mul _ _ _).symm
  · rw [Finset.sum_add_distrib]
    linarith

/-- `ClosedPatchJets` for scalar multiplication. -/
def smulClosedPatchJets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (c : ℝ) (J : ClosedPatchJets U f k) : ClosedPatchJets U (c • f) k where
  isOpen := J.isOpen
  contDiffOn := J.contDiffOn.const_smul c
  jet j x := c • J.jet j x
  agree := by
    intro j hj x hx
    change c • J.jet j x = iteratedFDerivWithin ℝ j (c • f) U x
    rw [J.agree j hj hx,
      iteratedFDerivWithin_const_smul_apply (J.contDiffOn.of_le (by exact_mod_cast hj) x hx)
        J.isOpen.uniqueDiffOn hx]
  continuous := fun j hj ↦ (J.continuous j hj).const_smul c

theorem holderBudget_smulClosedPatchJets {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} {f : E → F} {k : ℕ}
    (c : ℝ) {J : ClosedPatchJets U f k} {ν B : ℝ} (hJ : HolderBudget J ν B) :
    HolderBudget (smulClosedPatchJets c J) ν (|c| * B) := by
  obtain ⟨M, H, hB, hS⟩ := hJ
  refine ⟨fun j ↦ |c| * M j, |c| * H,
    ⟨fun j hj ↦ mul_nonneg (abs_nonneg c) (hB.M_nonneg j hj),
      mul_nonneg (abs_nonneg c) hB.H_nonneg, ?_, ?_⟩, ?_⟩
  · intro j hj x hx
    change ‖c • J.jet j x‖ ≤ |c| * M j
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hB.jet_le j hj x hx) (abs_nonneg c)
  · intro x hx y hy hxy
    change ‖c • J.jet k x - c • J.jet k y‖ ≤ (|c| * H) * dist x y ^ ν
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hB.increment_le x hx y hy hxy) (abs_nonneg c)
  · rw [← Finset.mul_sum, ← mul_add]
    exact mul_le_mul_of_nonneg_left hS (abs_nonneg c)

/-- `HolderData` for `gradientWithin (liftField L d) (liftedTube h)` from
`HasClosedTubeHolder L h (m + 1) ν d`. -/
theorem holderData_gradientWithin_of_hasClosedTubeHolder {L : ℝ} {h : AddCircle L → ℝ}
    {m : ℕ} {ν : ℝ} {d : Pressure L} (hd : HasClosedTubeHolder L h (m + 1) ν d) :
    HolderData (liftedTube h) (gradientWithin (liftField L d) (liftedTube h)) m ν
      (closedTubeHolderNorm L h (m + 1) ν d) := by
  obtain ⟨Jd, hVal, Md, Hd, hBd⟩ := hd
  let Lgrad : (Cartesian →L[ℝ] ℝ) →L[ℝ] Cartesian :=
    (InnerProductSpace.toDual ℝ Cartesian).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hLgrad : ‖Lgrad‖ ≤ 1 := by
    apply Lgrad.opNorm_le_bound zero_le_one
    intro φ
    rw [one_mul]
    exact ((InnerProductSpace.toDual ℝ Cartesian).symm.norm_map φ).le
  have hGradEq : gradientWithin (liftField L d) (liftedTube h) =
      Lgrad ∘ fderivWithin ℝ (liftField L d) (liftedTube h) := rfl
  rw [hGradEq]
  refine ⟨compLeftClosedPatchJets Lgrad (fun x ↦ (Lgrad.le_opNorm x).trans
    (mul_le_of_le_one_left (norm_nonneg _) hLgrad)) Jd.derivative, ?_⟩
  have hBudD : HolderBudget Jd ν (closedTubeHolderNorm L h (m + 1) ν d) := by
    rw [← closedTubeHolderNorm_eq_holderNorm Jd hVal]
    exact holderBudget_of_holderBound hBd
  have hDerivNorm : Jd.derivative.holderNorm ν ≤ closedTubeHolderNorm L h (m + 1) ν d := by
    rw [← closedTubeHolderNorm_eq_holderNorm Jd hVal]
    exact AppB.Lemma01Estimate.derivative_holderNorm_le Jd ν
  have hBudDeriv : HolderBudget Jd.derivative ν (closedTubeHolderNorm L h (m + 1) ν d) := by
    have hBound' := hBd.derivative
    obtain ⟨M', H', hB', hS'⟩ := holderBudget_of_holderBound hBound'
    exact ⟨M', H', hB', hS'.trans hDerivNorm⟩
  exact holderBudget_compLeftClosedPatchJets Lgrad hLgrad hBudDeriv

end ClosedPatchJetsLemmas

section WallBridge

private def transverseToProd : Transverse →L[ℝ] ℝ × ℝ where
  toFun w := (w 0, w 1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := (PiLp.continuous_apply 2 _ 0).prodMk (PiLp.continuous_apply 2 _ 1)

private theorem norm_transverseToProd_le : ‖transverseToProd‖ ≤ 1 := by
  apply transverseToProd.opNorm_le_bound zero_le_one
  intro w
  rw [one_mul]
  change max ‖w 0‖ ‖w 1‖ ≤ ‖w‖
  exact max_le (PiLp.norm_apply_le w 0) (PiLp.norm_apply_le w 1)

private theorem dist_transverseToProd_le (x y : Transverse) :
    dist (transverseToProd x) (transverseToProd y) ≤ dist x y := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact (transverseToProd.le_opNorm (x - y)).trans
    (mul_le_of_le_one_left (norm_nonneg _) norm_transverseToProd_le)

private theorem wallPullback_comp_transverseToProd {L : ℝ} (h : AddCircle L → ℝ)
    (b : PeriodicSpace L → Cartesian) :
    wallPullback L h b ∘ transverseToProd = liftField L b ∘ tubeWallPoint L h := by
  funext w
  simp only [Function.comp_apply, wallPullback, transverseToProd, tubeWallPoint, wallParam,
    liftCircle]
  rfl

theorem wallHolderNorm_nonneg {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ} {ν : ℝ}
    (b : PeriodicSpace L → Cartesian) :
    0 ≤ wallHolderNorm L h k ν b := by
  unfold wallHolderNorm
  by_cases hNE : ({r : ℝ | ∃ J : ClosedPatchJets (univ : Set (ℝ × ℝ)) (wallPullback L h b) k,
      r = J.holderNorm ν}).Nonempty
  · apply le_csInf hNE
    rintro _ ⟨J, rfl⟩
    exact holderNorm_nonneg J ν
  · rw [not_nonempty_iff_eq_empty.mp hNE, Real.sInf_empty]

theorem wallHolderNorm_eq_holderNorm {L : ℝ} {h : AddCircle L → ℝ} {k : ℕ} {ν : ℝ}
    {b : PeriodicSpace L → Cartesian}
    (J : ClosedPatchJets (univ : Set (ℝ × ℝ)) (wallPullback L h b) k) :
    J.holderNorm ν = wallHolderNorm L h k ν b := by
  apply le_antisymm
  · refine le_csInf ⟨J.holderNorm ν, J, rfl⟩ ?_
    rintro _ ⟨J', rfl⟩
    rw [closedPatchJets_holderNorm_eq J J' ν]
  · exact csInf_le ⟨0, by rintro _ ⟨J', rfl⟩; exact holderNorm_nonneg J' ν⟩ ⟨J, rfl⟩

theorem holderData_wall_of_hasWallHolder {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} (hν₀ : 0 ≤ ν) {b : PeriodicSpace L → Cartesian}
    (hb : HasWallHolder L h k ν b) :
    HolderData (univ : Set Transverse) (liftField L b ∘ tubeWallPoint L h) k ν
      (wallHolderNorm L h k ν b) := by
  obtain ⟨Jb, M, H, hBound⟩ := hb
  have hBud := holderBudget_of_holderBound hBound
  rw [wallHolderNorm_eq_holderNorm Jb] at hBud
  obtain ⟨M', H', hB', hSum⟩ := hBud
  rw [← wallPullback_comp_transverseToProd]
  let J : ClosedPatchJets (univ : Set Transverse) (wallPullback L h b ∘ transverseToProd) k :=
    { isOpen := isOpen_univ
      contDiffOn := Jb.contDiffOn.comp transverseToProd.contDiff.contDiffOn (mapsTo_univ _ _)
      jet j x := (Jb.jet j (transverseToProd x)).compContinuousLinearMap fun _ ↦ transverseToProd
      agree := by
        intro j hj x _
        change (Jb.jet j (transverseToProd x)).compContinuousLinearMap (fun _ ↦ transverseToProd) =
          iteratedFDerivWithin ℝ j (wallPullback L h b ∘ transverseToProd) univ x
        rw [Jb.agree j hj (mem_univ _), iteratedFDerivWithin_univ, iteratedFDerivWithin_univ,
          transverseToProd.iteratedFDeriv_comp_right
            ((contDiffOn_univ.mp Jb.contDiffOn).of_le (by exact_mod_cast hj)) x le_rfl]
      continuous := by
        intro j hj
        have h1 : Continuous (fun x : Transverse ↦ Jb.jet j (transverseToProd x)) :=
          continuousOn_univ.mp ((Jb.continuous j hj).comp transverseToProd.continuous.continuousOn
            (by rw [closure_univ]; exact mapsTo_univ _ _))
        have hcomp : Continuous (fun T : SpatialJet (ℝ × ℝ) Cartesian j ↦
            T.compContinuousLinearMap fun _ : Fin j ↦ transverseToProd) := by
          let Lcomp : SpatialJet (ℝ × ℝ) Cartesian j →ₗ[ℝ] SpatialJet Transverse Cartesian j :=
            { toFun := fun T ↦ T.compContinuousLinearMap fun _ ↦ transverseToProd
              map_add' := fun T₁ T₂ ↦ by ext m; rfl
              map_smul' := fun c T ↦ by ext m; rfl }
          refine (Lcomp.mkContinuous (‖transverseToProd‖ ^ j) fun T ↦ ?_).continuous
          exact (T.norm_compContinuousLinearMap_le _).trans
            (by rw [Finset.prod_const, Finset.card_fin, mul_comm])
        exact (hcomp.comp h1).continuousOn }
  refine ⟨J, M', H', ⟨hB'.M_nonneg, hB'.H_nonneg, ?_, ?_⟩, hSum⟩
  · intro j hj x _
    change ‖(Jb.jet j (transverseToProd x)).compContinuousLinearMap (fun _ ↦ transverseToProd)‖ ≤ M' j
    refine ((Jb.jet j (transverseToProd x)).norm_compContinuousLinearMap_le _).trans ?_
    have hPow : (∏ _ : Fin j, ‖transverseToProd‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg _) norm_transverseToProd_le
    exact (mul_le_of_le_one_right (norm_nonneg _) hPow).trans
      (hB'.jet_le j hj (transverseToProd x) (by simp))
  · intro x _ y _ hxy
    change ‖(Jb.jet k (transverseToProd x)).compContinuousLinearMap (fun _ ↦ transverseToProd) -
      (Jb.jet k (transverseToProd y)).compContinuousLinearMap (fun _ ↦ transverseToProd)‖ ≤
      H' * dist x y ^ ν
    have hSub :
        (Jb.jet k (transverseToProd x)).compContinuousLinearMap (fun _ ↦ transverseToProd) -
        (Jb.jet k (transverseToProd y)).compContinuousLinearMap (fun _ ↦ transverseToProd) =
        (Jb.jet k (transverseToProd x) - Jb.jet k (transverseToProd y)).compContinuousLinearMap
          fun _ ↦ transverseToProd := by
      ext m; rfl
    rw [hSub]
    have hPow : (∏ _ : Fin k, ‖transverseToProd‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_fin]
      exact pow_le_one₀ (norm_nonneg _) norm_transverseToProd_le
    have hNorm :
        ‖(Jb.jet k (transverseToProd x) - Jb.jet k (transverseToProd y)).compContinuousLinearMap
          fun _ ↦ transverseToProd‖ ≤
        ‖Jb.jet k (transverseToProd x) - Jb.jet k (transverseToProd y)‖ :=
      ((Jb.jet k (transverseToProd x) - Jb.jet k (transverseToProd y)).norm_compContinuousLinearMap_le
        _).trans (mul_le_of_le_one_right (norm_nonneg _) hPow)
    by_cases hT : transverseToProd x = transverseToProd y
    · have hZero : ((Jb.jet k (transverseToProd x) - Jb.jet k (transverseToProd y)).compContinuousLinearMap
          fun _ ↦ transverseToProd) = 0 := by
        ext m; simp [hT]
      rw [hZero, norm_zero]
      exact mul_nonneg hB'.H_nonneg (Real.rpow_nonneg dist_nonneg _)
    · have hInc := hB'.increment_le (transverseToProd x) (by simp) (transverseToProd y) (by simp) hT
      have hDist : dist (transverseToProd x) (transverseToProd y) ^ ν ≤ dist x y ^ ν :=
        Real.rpow_le_rpow dist_nonneg (dist_transverseToProd_le x y) hν₀
      exact hNorm.trans (hInc.trans (mul_le_mul_of_nonneg_left hDist hB'.H_nonneg))

theorem norm_wallPullback_le_wallHolderNorm {L : ℝ} {h : AddCircle L → ℝ}
    {k : ℕ} {ν : ℝ} {b : PeriodicSpace L → Cartesian}
    (hb : HasWallHolder L h k ν b) (p : ℝ × ℝ) :
    ‖wallPullback L h b p‖ ≤ wallHolderNorm L h k ν b := by
  obtain ⟨J, M, H, hBound⟩ := hb
  have hBud := holderBudget_of_holderBound hBound
  obtain ⟨M', H', hB', hSum⟩ := hBud
  have h1 : ‖wallPullback L h b p‖ = ‖J.jet 0 p Fin.elim0‖ := by
    rw [← J.value_eq (mem_univ p)]; rfl
  have h2 : ‖J.jet 0 p Fin.elim0‖ ≤ ‖J.jet 0 p‖ := by
    simpa only [Fin.prod_univ_zero, mul_one] using (J.jet 0 p).le_opNorm Fin.elim0
  have h3 : ‖J.jet 0 p‖ ≤ M' 0 := hB'.jet_le 0 (Nat.zero_le k) p (by simp)
  have h4 : M' 0 ≤ (∑ j ∈ Finset.range (k + 1), M' j) + H' := by
    have hS := Finset.single_le_sum (fun j hj ↦ hB'.M_nonneg j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (Finset.mem_range.mpr (Nat.zero_lt_succ k))
    linarith [hB'.H_nonneg]
  rw [← wallHolderNorm_eq_holderNorm J]
  exact h1.trans_le (h2.trans (h3.trans (h4.trans hSum)))

end WallBridge

section MeasureAndEquivariance

/-- `tubeWallPairing` equals the integral over `periodicWallMeasure h`. -/
theorem tubeWallPairing_eq_integral_periodicWallMeasure {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hp : ∀ z, 0 ≤ h z)
    {b ψ : PeriodicSpace L → Cartesian}
    (hb : ContinuousOn (fun p : ℝ × ℝ ↦ liftField L b (wallParam (liftCircle L h) p.1 p.2))
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L))
    (hψ : ContinuousOn (fun p : ℝ × ℝ ↦ liftField L ψ (wallParam (liftCircle L h) p.1 p.2))
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L))
    (hh : Continuous (liftCircle L h)) (hd : Continuous (deriv (liftCircle L h))) :
    tubeWallPairing L h (liftField L b) (liftField L ψ) =
      ∫ p, ⟪b (periodicWallPoint h p),
        ψ (periodicWallPoint h p)⟫_ℝ ∂periodicWallMeasure h := by
  let g (p : ℝ × ℝ) : ℝ :=
    ⟪liftField L b (wallParam (liftCircle L h) p.1 p.2),
      liftField L ψ (wallParam (liftCircle L h) p.1 p.2)⟫_ℝ *
      (liftCircle L h p.2 * normalFactor (liftCircle L h) p.2)
  have hgPoint (p : ℝ × ℝ) :
      ⟪b (periodicWallPoint h p),
        ψ (periodicWallPoint h p)⟫_ℝ *
        (liftCircle L h p.2 * normalFactor (liftCircle L h) p.2) = g p := rfl
  have hgCont : ContinuousOn g (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L) := by
    have hN : Continuous (normalFactor (liftCircle L h)) :=
      (continuous_const.add (hd.pow 2)).sqrt
    exact (hb.inner hψ).mul ((hh.comp continuous_snd).mul (hN.comp continuous_snd)).continuousOn
  have hgInt : Integrable g (wallParameterMeasure L) := by
    have hSub : Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ico (0 : ℝ) L ⊆
        Icc (0 : ℝ) (2 * Real.pi) ×ˢ Icc (0 : ℝ) L :=
      prod_mono Ioc_subset_Icc_self Ico_subset_Icc_self
    have hOn : IntegrableOn g (Ioc (0 : ℝ) (2 * Real.pi) ×ˢ Ico (0 : ℝ) L)
        (volume.prod volume) :=
      (hgCont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set hSub
    unfold wallParameterMeasure
    rw [Measure.prod_restrict]
    exact hOn
  have hgIntIco : Integrable g (((volume : Measure ℝ).restrict (Ico 0 (2 * Real.pi))).prod
      ((volume : Measure ℝ).restrict (Ico 0 L))) := by
    rwa [restrict_Ico_eq_restrict_Ioc]
  rw [periodicWallMeasure_eq_wallParameterDensity hp]
  have hDens :
      (∫ p, ⟪b (periodicWallPoint h p),
        ψ (periodicWallPoint h p)⟫_ℝ ∂(wallParameterMeasure L).withDensity
          (fun p ↦ ENNReal.ofReal (liftCircle L h p.2 * normalFactor (liftCircle L h) p.2))) =
        ∫ p, g p ∂wallParameterMeasure L := by
    rw [integral_withDensity_eq_integral_toReal_smul₀]
    · apply integral_congr_ae
      filter_upwards with p
      have hNonneg : 0 ≤ liftCircle L h p.2 * normalFactor (liftCircle L h) p.2 :=
        mul_nonneg (hp _) (normalFactor_pos _ _).le
      rw [ENNReal.toReal_ofReal hNonneg, smul_eq_mul, mul_comm, hgPoint]
    · exact ((hh.comp continuous_snd).mul
        ((continuous_const.add (hd.pow 2)).sqrt.comp continuous_snd)).measurable.ennreal_ofReal.aemeasurable
    · exact Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top
  rw [hDens, show wallParameterMeasure L = ((volume : Measure ℝ).restrict (Ioc 0 (2 * Real.pi))).prod
    ((volume : Measure ℝ).restrict (Ico 0 L)) from rfl, ← restrict_Ico_eq_restrict_Ioc]
  rw [integral_prod_symm g hgIntIco]
  have hWP (θ z : ℝ) :
      tubeWallPoint L h (WithLp.toLp 2 ![θ, z]) = wallParam (liftCircle L h) θ z := by
    ext i; fin_cases i <;> simp [tubeWallPoint, wallParam]
  unfold tubeWallPairing g
  simp_rw [hWP]
  rfl

/-- `O(2)`-equivariance on `closure (tube h)` gives `VelocityEquivariantAE` on `tube h`. -/
theorem velocityEquivariantAE_of_o2 {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} (hc : Continuous h)
    {u : Velocity L} (hu : VelocityO2EquivariantOn (closure (tube h)) u) :
    VelocityEquivariantAE h u := by
  refine ⟨fun θ ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
    filter_upwards [ae_restrict_mem (isOpen_tube hc).measurableSet] with x hx
    change u (periodicRotation L (r : Real.Angle) x) = rotation (r : Real.Angle) (u x)
    rw [periodicRotation_real, rotation_real]
    exact (hu x (subset_closure hx)).1 r
  · filter_upwards [ae_restrict_mem (isOpen_tube hc).measurableSet] with x hx
    have hRefX : periodicReflection L x = (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) := by
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · rfl
    rw [hRefX, reflection_apply]
    exact (hu x (subset_closure hx)).2

/-- `O(2)`-invariance on `closure (tube h)` gives `ScalarInvariantAE` on `tube h`. -/
theorem scalarInvariantAE_of_o2 {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ} (hc : Continuous h)
    {q : Pressure L} (hq : ScalarO2InvariantOn (closure (tube h)) q) :
    ScalarInvariantAE h q := by
  refine ⟨fun θ ↦ ?_, ?_⟩
  · obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective θ
    filter_upwards [ae_restrict_mem (isOpen_tube hc).measurableSet] with x hx
    change q (periodicRotation L (r : Real.Angle) x) = q x
    rw [periodicRotation_real]
    exact (hq x (subset_closure hx)).1 r
  · filter_upwards [ae_restrict_mem (isOpen_tube hc).measurableSet] with x hx
    have hRefX : periodicReflection L x = (WithLp.toLp 2 ![x.1 0, -x.1 1], x.2) := by
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · rfl
    rw [hRefX]
    exact (hq x (subset_closure hx)).2

end MeasureAndEquivariance

section ClosedTubeRegularity

private def cellRep (L : ℝ) [Fact (0 < L)] (q : PeriodicSpace L) : Cartesian :=
  WithLp.toLp 2 ![q.1 0, q.1 1, (AddCircle.equivIco L 0 q.2 : ℝ)]

private theorem cellRep_two {L : ℝ} [Fact (0 < L)] (q : PeriodicSpace L) :
    cellRep L q 2 = (AddCircle.equivIco L 0 q.2 : ℝ) := rfl

private theorem periodicProjection_cellRep {L : ℝ} [Fact (0 < L)] (q : PeriodicSpace L) :
    periodicProjection L (cellRep L q) = q := by
  apply Prod.ext
  · ext i; fin_cases i <;> simp [cellRep, periodicProjection]
  · exact AddCircle.coe_equivIco

private theorem cellRep_two_mem {L : ℝ} [Fact (0 < L)] (q : PeriodicSpace L) :
    cellRep L q 2 ∈ Ico 0 L := by
  simpa [cellRep, zero_add] using (AddCircle.equivIco L 0 q.2).2

private theorem subset_liftedClosedTube {L : ℝ} {h : AddCircle L → ℝ} :
    liftedTube h ⊆ liftedClosedTube h :=
  fun _ hx ↦ subset_closure hx

private theorem liftField_periodic_zsmul {α : Type*} {L : ℝ} (F : PeriodicSpace L → α)
    (n : ℤ) (x : Cartesian) :
    liftField L F (x + WithLp.toLp 2 ![0, 0, n • L]) = liftField L F x := by
  have hPrj : periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L]) = periodicProjection L x := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [periodicProjection]
    · change ((x 2 : AddCircle L) + ((n • L : ℝ) : AddCircle L)) = (x 2 : AddCircle L)
      exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩)
  exact congrArg F hPrj

private theorem liftField_fderiv_periodic_zsmul {L : ℝ} (F : PeriodicSpace L → ℝ)
    (n : ℤ) (x : Cartesian) :
    fderiv ℝ (liftField L F) (x + WithLp.toLp 2 ![0, 0, n • L]) =
      fderiv ℝ (liftField L F) x := by
  let s : Cartesian := WithLp.toLp 2 ![0, 0, n • L]
  have hFun : (fun y ↦ liftField L F (y + s)) = liftField L F :=
    funext fun y ↦ liftField_periodic_zsmul F n y
  have hComp : fderiv ℝ (fun y ↦ liftField L F (y + s)) x =
      fderiv ℝ (liftField L F) (x + s) :=
    fderiv_comp_add_right s
  rw [← hComp, hFun]

private theorem mem_liftedTube_zsmul {L : ℝ} {h : AddCircle L → ℝ} (n : ℤ) (x : Cartesian) :
    x + WithLp.toLp 2 ![0, 0, n • L] ∈ liftedTube h ↔ x ∈ liftedTube h := by
  change periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L]) ∈ tube h ↔
    periodicProjection L x ∈ tube h
  have hPrj : periodicProjection L (x + WithLp.toLp 2 ![0, 0, n • L]) = periodicProjection L x := by
    apply Prod.ext
    · ext i; fin_cases i <;> simp [periodicProjection]
    · change ((x 2 : AddCircle L) + ((n • L : ℝ) : AddCircle L)) = (x 2 : AddCircle L)
      exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr ⟨-n, by simp⟩)
  rw [hPrj]

/-- Mean value bound on a segment `[0, 1]` whose half-open interior `[0, 1)` stays inside
`liftedTube h` and endpoints lie in `liftedClosedTube h`. -/
private theorem mvt_segment_bound {L : ℝ} {h : AddCircle L → ℝ} (_hc : Continuous h)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Cartesian → G} {D : Cartesian → Cartesian →L[ℝ] G}
    (hFCont : ContinuousOn F (liftedClosedTube h))
    (hFD : ∀ x ∈ liftedTube h, HasFDerivAt F (D x) x)
    {a b : Cartesian} (_ha : a ∈ liftedClosedTube h) (hb : b ∈ liftedClosedTube h)
    (hSeg : ∀ t ∈ Ico (0 : ℝ) 1, a + t • (b - a) ∈ liftedTube h)
    {y : Cartesian} {ε : ℝ}
    (hBound : ∀ t ∈ Ico (0 : ℝ) 1, ‖D (a + t • (b - a)) - D y‖ ≤ ε) :
    ‖F b - F a - D y (b - a)‖ ≤ ε * ‖b - a‖ := by
  let γ : ℝ → Cartesian := fun t ↦ a + t • (b - a)
  let g : ℝ → G := fun t ↦ F (γ t) - D y (γ t)
  have hγCont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hγClosed : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ liftedClosedTube h := by
    intro t ht
    rcases eq_or_lt_of_le ht.2 with rfl | htLt
    · simpa [γ] using hb
    · exact subset_closure (hSeg t ⟨ht.1, htLt⟩)
  have hgCont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (hFCont.comp hγCont.continuousOn (fun t ht ↦ hγClosed t ht)).sub
      ((D y).continuous.comp hγCont).continuousOn
  have hgDeriv : ∀ t ∈ Ico (0 : ℝ) 1,
      HasDerivWithinAt g ((D (γ t) - D y) (b - a)) (Ici t) t := by
    intro t ht
    have hγD : HasDerivAt γ (b - a) t := by
      have h0 : HasDerivAt γ ((1 : ℝ) • (b - a)) t := ((hasDerivAt_id t).smul_const (b - a)).const_add a
      rwa [one_smul] at h0
    have hFDt : HasDerivAt (fun s ↦ F (γ s)) (D (γ t) (b - a)) t :=
      (hFD (γ t) (hSeg t ht)).comp_hasDerivAt t hγD
    have hLDt : HasDerivAt (fun s ↦ D y (γ s)) (D y (b - a)) t :=
      (D y).hasFDerivAt.comp_hasDerivAt t hγD
    exact (hFDt.sub hLDt).hasDerivWithinAt
  have hBound' : ∀ t ∈ Ico (0 : ℝ) 1, ‖(D (γ t) - D y) (b - a)‖ ≤ ε * ‖b - a‖ := by
    intro t ht
    exact ((D (γ t) - D y).le_opNorm (b - a)).trans
      (mul_le_mul_of_nonneg_right (hBound t ht) (norm_nonneg _))
  have hMVT := norm_image_sub_le_of_norm_deriv_right_le_segment hgCont hgDeriv hBound'
    1 (right_mem_Icc.2 zero_le_one)
  have hg0 : g 0 = F a - D y a := by simp [g, γ]
  have hg1 : g 1 = F b - D y b := by simp [g, γ]
  have hEq : F b - F a - D y (b - a) = g 1 - g 0 := by
    rw [hg1, hg0, map_sub]
    abel
  rw [hEq]
  simpa only [sub_zero, mul_one] using hMVT

/-- Positive bounds and Lipschitz constant for a positive `C¹` profile `liftCircle L h`. -/
private theorem exists_tube_profile_bounds {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    ∃ h_min h_max M_h : ℝ,
      0 < h_min ∧ 0 ≤ h_max ∧ 0 ≤ M_h ∧
      (∀ z : ℝ, h_min ≤ liftCircle L h z) ∧
      (∀ z : ℝ, liftCircle L h z ≤ h_max) ∧
      (∀ z₁ z₂ : ℝ, |liftCircle L h z₁ - liftCircle L h z₂| ≤ M_h * |z₁ - z₂|) := by
  have hL : (0 : ℝ) < L := Fact.out
  have hcL : Continuous (liftCircle L h) := hh.continuous
  obtain ⟨zmin, _, hzmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0, left_mem_Icc.mpr hL.le⟩ hcL.continuousOn
  obtain ⟨zmax, _, hzmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hL.le⟩ hcL.continuousOn
  have hh_min_pos : 0 < liftCircle L h zmin := hp (zmin : AddCircle L)
  have hh_min : ∀ z : ℝ, liftCircle L h zmin ≤ liftCircle L h z := by
    intro z
    let kZ : ℤ := ⌊z / L⌋
    let z0 : ℝ := z - (kZ : ℝ) * L
    have hz0 : z0 ∈ Icc 0 L := by
      have h1 : (kZ : ℝ) * L ≤ z := (le_div_iff₀ hL).mp (Int.floor_le (z / L))
      have h2 : z < ((kZ : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (z / L))
      exact ⟨by linarith, by linarith⟩
    have hEq : liftCircle L h z = liftCircle L h z0 := by
      have hpL := (liftCircle_periodic h).zsmul kZ z0
      simp only [zsmul_eq_mul] at hpL
      rw [← hpL]; congr 1; dsimp [z0]; ring
    rw [hEq]; exact hzmin hz0
  have hh_max : ∀ z : ℝ, liftCircle L h z ≤ liftCircle L h zmax := by
    intro z
    let kZ : ℤ := ⌊z / L⌋
    let z0 : ℝ := z - (kZ : ℝ) * L
    have hz0 : z0 ∈ Icc 0 L := by
      have h1 : (kZ : ℝ) * L ≤ z := (le_div_iff₀ hL).mp (Int.floor_le (z / L))
      have h2 : z < ((kZ : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (z / L))
      exact ⟨by linarith, by linarith⟩
    have hEq : liftCircle L h z = liftCircle L h z0 := by
      have hpL := (liftCircle_periodic h).zsmul kZ z0
      simp only [zsmul_eq_mul] at hpL
      rw [← hpL]; congr 1; dsimp [z0]; ring
    rw [hEq]; exact hzmax hz0
  have hDerivCont : Continuous (deriv (liftCircle L h)) :=
    (hh.continuous_deriv le_rfl).comp continuous_id
  obtain ⟨zd, _, hzd⟩ := isCompact_Icc.exists_isMaxOn
    ⟨0, left_mem_Icc.mpr hL.le⟩ hDerivCont.abs.continuousOn
  have hDerivBd : ∀ z : ℝ, ‖deriv (liftCircle L h) z‖ ≤ |deriv (liftCircle L h) zd| := by
    intro z
    let kZ : ℤ := ⌊z / L⌋
    let z0 : ℝ := z - (kZ : ℝ) * L
    have hz0 : z0 ∈ Icc 0 L := by
      have h1 : (kZ : ℝ) * L ≤ z := (le_div_iff₀ hL).mp (Int.floor_le (z / L))
      have h2 : z < ((kZ : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (z / L))
      exact ⟨by linarith, by linarith⟩
    have hPerD : deriv (liftCircle L h) z = deriv (liftCircle L h) z0 := by
      have hShift : (fun t ↦ liftCircle L h (t + (kZ : ℝ) * L)) = liftCircle L h := by
        funext t
        have hpL := (liftCircle_periodic h).zsmul kZ t
        simp only [zsmul_eq_mul] at hpL
        exact hpL
      have hD := congrFun (congrArg deriv hShift) z0
      have hChain : deriv (fun t ↦ liftCircle L h (t + (kZ : ℝ) * L)) z0 =
          deriv (liftCircle L h) (z0 + (kZ : ℝ) * L) := by
        have hd0 := ((hh.differentiable one_ne_zero) (z0 + (kZ : ℝ) * L)).hasDerivAt.comp z0
          ((hasDerivAt_id z0).add_const ((kZ : ℝ) * L))
        simpa only [Function.comp_def, id_eq, mul_one] using hd0.deriv
      rw [hChain] at hD
      rw [show z = z0 + (kZ : ℝ) * L from by dsimp [z0]; ring]
      exact hD
    rw [Real.norm_eq_abs, hPerD]
    exact hzd hz0
  have hLip : ∀ z₁ z₂ : ℝ, |liftCircle L h z₁ - liftCircle L h z₂| ≤
      |deriv (liftCircle L h) zd| * |z₁ - z₂| := by
    intro z₁ z₂
    simpa only [Real.norm_eq_abs, abs_sub_comm] using
      convex_univ.norm_image_sub_le_of_norm_deriv_le (fun w _ ↦ hh.differentiable one_ne_zero w)
        (fun w _ ↦ hDerivBd w) (mem_univ z₂) (mem_univ z₁)
  exact ⟨liftCircle L h zmin, liftCircle L h zmax, |deriv (liftCircle L h) zd|,
    hh_min_pos, hh_min_pos.le.trans (hh_min zmax), abs_nonneg _, hh_min, hh_max, hLip⟩

private theorem hasFDerivWithinAt_liftedClosedTube_of_open {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) (hh : ContDiff ℝ 1 (liftCircle L h))
    (hp : ∀ z, 0 < h z) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Cartesian → G} {D : Cartesian → Cartesian →L[ℝ] G}
    (hDCont : ContinuousOn D (liftedClosedTube h))
    (hFCont : ContinuousOn F (liftedClosedTube h))
    (hFD_open : ∀ x ∈ liftedTube h, HasFDerivAt F (D x) x)
    {y : Cartesian} (hy : y ∈ liftedClosedTube h) :
    HasFDerivWithinAt F (D y) (liftedClosedTube h) y := by
  obtain ⟨h_min, h_max, M_h, hh_min_pos, hMaxNonneg, hM_h_nonneg, hh_min, hh_max, hLip⟩ :=
    exists_tube_profile_bounds hh hp
  have hHorBound : ∀ x ∈ liftedClosedTube h,
      ‖WithLp.toLp 2 ![x 0, x 1]‖ ≤ liftCircle L h (x 2) := by
    intro x hx
    rw [mem_liftedClosedTube_iff_definingFunction_le hc hp, tubeDefiningFunction, sub_nonpos] at hx
    have hPos : 0 ≤ liftCircle L h (x 2) := (hp ((periodicProjection L x).2)).le
    rw [EuclideanSpace.norm_eq, Real.sqrt_le_iff]
    exact ⟨hPos, by simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hx⟩
  rw [hasFDerivWithinAt_iff_tendsto, Metric.tendsto_nhdsWithin_nhds]
  exact fun ε hε ↦ by
    obtain ⟨K_M, hK_M_pos, hK_M_eq⟩ : ∃ K_M : ℝ, 0 < K_M ∧ K_M = 2 * (M_h + 1) / h_min :=
      ⟨2 * (M_h + 1) / h_min, by positivity, rfl⟩
    obtain ⟨C_seg, hC_seg_pos, hC_seg_eq⟩ : ∃ C_seg : ℝ, 0 < C_seg ∧ C_seg = 2 * K_M * h_max + 2 :=
      ⟨2 * K_M * h_max + 2, by positivity, rfl⟩
    obtain ⟨ε', hε', hε'_eq⟩ : ∃ ε' : ℝ, 0 < ε' ∧ ε' = ε / C_seg :=
      ⟨ε / C_seg, div_pos hε hC_seg_pos, rfl⟩
    obtain ⟨δ, hδ, hδB⟩ := Metric.continuousWithinAt_iff.mp (hDCont y hy) ε' hε'
    let r : ℝ := min (δ / C_seg) (1 / (4 * K_M))
    have hr : 0 < r := lt_min (div_pos hδ hC_seg_pos) (by positivity)
    refine ⟨r, hr, fun x hx hxyDist ↦ ?_⟩
    rw [dist_zero_right]
    by_cases hxy : x = y
    · subst hxy; simp [hε]
    have hNormPos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
    have hxyR : ‖x - y‖ < r := by simpa [dist_eq_norm] using hxyDist
    obtain ⟨σ, hσ_eq⟩ : ∃ σ : ℝ, σ = K_M * ‖x - y‖ := ⟨K_M * ‖x - y‖, rfl⟩
    have hσPos : 0 < σ := by rw [hσ_eq]; exact mul_pos hK_M_pos hNormPos
    have hσLt : σ < 1 / 4 := by
      have h1 : ‖x - y‖ < 1 / (4 * K_M) := hxyR.trans_le (min_le_right _ _)
      have h2 := mul_lt_mul_of_pos_left h1 hK_M_pos
      rw [hσ_eq]
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, hK_M_pos.ne'] using h2
    let shrink (σ₀ : ℝ) (z : Cartesian) : Cartesian :=
      WithLp.toLp 2 ![(1 - σ₀) * z 0, (1 - σ₀) * z 1, z 2]
    let y_in : Cartesian := shrink σ y
    let x_in : Cartesian := shrink σ x
    have hShrink_tube : ∀ {z : Cartesian} {σ₀ : ℝ}, z ∈ liftedClosedTube h → 0 < σ₀ → σ₀ < 1 →
        shrink σ₀ z ∈ liftedTube h := by
      intro z σ₀ hz hσ0 hσ1
      change ‖(periodicProjection L (shrink σ₀ z)).1‖ < h (periodicProjection L (shrink σ₀ z)).2
      have hHorEq : (periodicProjection L (shrink σ₀ z)).1 =
          (1 - σ₀) • WithLp.toLp 2 ![z 0, z 1] := by
        ext i; fin_cases i <;> simp [periodicProjection, shrink]
      have hz2Eq : (periodicProjection L (shrink σ₀ z)).2 = (periodicProjection L z).2 := rfl
      rw [hHorEq, hz2Eq, norm_smul, Real.norm_of_nonneg (by linarith)]
      have hLe := hHorBound z hz
      have hPosZ : 0 < liftCircle L h (z 2) := hp ((periodicProjection L z).2)
      change (1 - σ₀) * ‖WithLp.toLp 2 ![z 0, z 1]‖ < liftCircle L h (z 2)
      calc (1 - σ₀) * ‖WithLp.toLp 2 ![z 0, z 1]‖
          ≤ (1 - σ₀) * liftCircle L h (z 2) := mul_le_mul_of_nonneg_left hLe (by linarith)
        _ < liftCircle L h (z 2) := by nlinarith [hPosZ, hσ0]
    have hy_in_tube : y_in ∈ liftedTube h := hShrink_tube hy hσPos (by linarith)
    have hx_in_tube : x_in ∈ liftedTube h := hShrink_tube hx hσPos (by linarith)
    have hSeg1 : ∀ t ∈ Ico (0 : ℝ) 1, y_in + t • (y - y_in) ∈ liftedTube h := by
      intro t ht
      have hEq : y_in + t • (y - y_in) = shrink ((1 - t) * σ) y := by
        ext i; fin_cases i <;> simp [shrink, y_in] <;> ring
      rw [hEq]
      exact hShrink_tube hy (mul_pos (sub_pos.mpr ht.2) hσPos)
        (by nlinarith [ht.1, ht.2, hσPos, hσLt])
    have hSeg3 : ∀ t ∈ Ico (0 : ℝ) 1, x_in + t • (x - x_in) ∈ liftedTube h := by
      intro t ht
      have hEq : x_in + t • (x - x_in) = shrink ((1 - t) * σ) x := by
        ext i; fin_cases i <;> simp [shrink, x_in] <;> ring
      rw [hEq]
      exact hShrink_tube hx (mul_pos (sub_pos.mpr ht.2) hσPos)
        (by nlinarith [ht.1, ht.2, hσPos, hσLt])
    have hSeg2 : ∀ t ∈ Ico (0 : ℝ) 1, y_in + t • (x_in - y_in) ∈ liftedTube h := by
      intro t ht
      let zt := y_in + t • (x_in - y_in)
      change ‖WithLp.toLp 2 ![zt 0, zt 1]‖ < liftCircle L h (zt 2)
      have hHorZt : WithLp.toLp 2 ![zt 0, zt 1] =
          (1 - σ) • ((1 - t) • WithLp.toLp 2 ![y 0, y 1] + t • WithLp.toLp 2 ![x 0, x 1]) := by
        ext i; fin_cases i <;> simp [zt, y_in, x_in, shrink] <;> ring
      have hZ2Eq : zt 2 = (1 - t) * y 2 + t * x 2 := by
        simp [zt, y_in, x_in, shrink]; ring
      have hHorNorm : ‖WithLp.toLp 2 ![zt 0, zt 1]‖ ≤
          (1 - σ) * ((1 - t) * liftCircle L h (y 2) + t * liftCircle L h (x 2)) := by
        rw [hHorZt, norm_smul, Real.norm_of_nonneg (by linarith)]
        refine mul_le_mul_of_nonneg_left ?_ (by linarith)
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
          exact mul_le_mul_of_nonneg_left (hHorBound y hy) (by linarith [ht.2])
        · rw [norm_smul, Real.norm_of_nonneg ht.1]
          exact mul_le_mul_of_nonneg_left (hHorBound x hx) ht.1
      have hY2Dist : |y 2 - zt 2| ≤ ‖x - y‖ := by
        have hC : |y 2 - zt 2| = t * |y 2 - x 2| := by
          rw [hZ2Eq, show y 2 - ((1 - t) * y 2 + t * x 2) = t * (y 2 - x 2) from by ring,
            abs_mul, abs_of_nonneg ht.1]
        rw [hC, abs_sub_comm (y 2) (x 2)]
        have hT1 : t * |x 2 - y 2| ≤ 1 * |x 2 - y 2| :=
          mul_le_mul_of_nonneg_right ht.2.le (abs_nonneg _)
        rw [one_mul] at hT1
        exact hT1.trans (by
          have hCA : |x 2 - y 2| = ‖(x - y) 2‖ := (Real.norm_eq_abs _).symm
          rw [hCA]; exact PiLp.norm_apply_le _ 2)
      have hX2Dist : |x 2 - zt 2| ≤ ‖x - y‖ := by
        have hC : |x 2 - zt 2| = (1 - t) * |x 2 - y 2| := by
          rw [hZ2Eq, show x 2 - ((1 - t) * y 2 + t * x 2) = (1 - t) * (x 2 - y 2) from by ring,
            abs_mul, abs_of_nonneg (by linarith [ht.2])]
        rw [hC]
        have hT1 : (1 - t) * |x 2 - y 2| ≤ 1 * |x 2 - y 2| :=
          mul_le_mul_of_nonneg_right (by linarith [ht.1]) (abs_nonneg _)
        rw [one_mul] at hT1
        exact hT1.trans (by
          have hCA : |x 2 - y 2| = ‖(x - y) 2‖ := (Real.norm_eq_abs _).symm
          rw [hCA]; exact PiLp.norm_apply_le _ 2)
      have hHY : liftCircle L h (y 2) ≤ liftCircle L h (zt 2) + M_h * ‖x - y‖ := by
        have hL1 := (abs_sub_le_iff.mp (hLip (y 2) (zt 2))).1
        linarith [mul_le_mul_of_nonneg_left hY2Dist hM_h_nonneg]
      have hHX : liftCircle L h (x 2) ≤ liftCircle L h (zt 2) + M_h * ‖x - y‖ := by
        have hL1 := (abs_sub_le_iff.mp (hLip (x 2) (zt 2))).1
        linarith [mul_le_mul_of_nonneg_left hX2Dist hM_h_nonneg]
      have hComb : (1 - t) * liftCircle L h (y 2) + t * liftCircle L h (x 2) ≤
          liftCircle L h (zt 2) + M_h * ‖x - y‖ := by nlinarith [ht.1, ht.2]
      have hStep1 : (1 - σ) * ((1 - t) * liftCircle L h (y 2) + t * liftCircle L h (x 2)) ≤
          (1 - σ) * (liftCircle L h (zt 2) + M_h * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hComb (by linarith)
      have hStep2 : (1 - σ) * (liftCircle L h (zt 2) + M_h * ‖x - y‖) <
          liftCircle L h (zt 2) := by
        have hMinZ := hh_min (zt 2)
        have hSigMin : M_h * ‖x - y‖ < σ * h_min := by
          have hEqSig : σ * h_min = 2 * (M_h + 1) * ‖x - y‖ := by
            rw [hσ_eq, hK_M_eq]; field_simp [hh_min_pos.ne']
          rw [hEqSig]; nlinarith
        have hSigZ : σ * h_min ≤ σ * liftCircle L h (zt 2) :=
          mul_le_mul_of_nonneg_left hMinZ hσPos.le
        have hDrop : (1 - σ) * (M_h * ‖x - y‖) ≤ M_h * ‖x - y‖ :=
          mul_le_of_le_one_left (mul_nonneg hM_h_nonneg hNormPos.le) (by linarith)
        linarith
      exact hHorNorm.trans_lt (hStep1.trans_lt hStep2)
    have hShrink_norm (z : Cartesian) (hzCl : z ∈ liftedClosedTube h) {s : ℝ} (hs : 0 ≤ s) :
        ‖shrink s z - z‖ ≤ s * h_max := by
      have hDiff : shrink s z - z = WithLp.toLp 2 ![(-s) * z 0, (-s) * z 1, 0] := by
        ext i; fin_cases i <;> simp [shrink] <;> ring
      have hNormEq : ‖shrink s z - z‖ = s * ‖WithLp.toLp 2 ![z 0, z 1]‖ := by
        rw [hDiff, show WithLp.toLp 2 ![(-s) * z 0, (-s) * z 1, 0] =
            (-s) • WithLp.toLp 2 ![z 0, z 1, 0] from by ext i; fin_cases i <;> simp,
          norm_smul, Real.norm_of_nonpos (by linarith), neg_neg]
        congr 1
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        congr 1
        simp [Fin.sum_univ_three, Fin.sum_univ_two]
      rw [hNormEq]
      exact mul_le_mul_of_nonneg_left ((hHorBound z hzCl).trans (hh_max (z 2))) hs
    have hXInYIn : ‖x_in - y_in‖ ≤ ‖x - y‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      apply Real.sqrt_le_sqrt
      simp only [Fin.sum_univ_three, PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
      have h0 : x_in 0 - y_in 0 = (1 - σ) * (x 0 - y 0) := by simp [x_in, y_in, shrink]; ring
      have h1 : x_in 1 - y_in 1 = (1 - σ) * (x 1 - y 1) := by simp [x_in, y_in, shrink]; ring
      have h2 : x_in 2 - y_in 2 = x 2 - y 2 := by simp [x_in, y_in, shrink]
      rw [h0, h1, h2, mul_pow, mul_pow]
      have h1σ : (1 - σ) ^ 2 ≤ 1 := by nlinarith [hσPos, hσLt]
      exact add_le_add (add_le_add (mul_le_of_le_one_left (sq_nonneg _) h1σ)
        (mul_le_of_le_one_left (sq_nonneg _) h1σ)) le_rfl
    have hYInNorm : ‖y_in - y‖ ≤ (K_M * h_max) * ‖x - y‖ := by
      have := hShrink_norm y hy hσPos.le
      calc ‖y_in - y‖ ≤ σ * h_max := this
        _ = (K_M * h_max) * ‖x - y‖ := by rw [hσ_eq]; ring
    have hXXInNorm : ‖x - x_in‖ ≤ (K_M * h_max) * ‖x - y‖ := by
      rw [norm_sub_rev]
      calc ‖x_in - x‖ ≤ σ * h_max := hShrink_norm x hx hσPos.le
        _ = (K_M * h_max) * ‖x - y‖ := by rw [hσ_eq]; ring
    have hCloseBall : ∀ {w : Cartesian}, w ∈ liftedClosedTube h →
        ‖w - y‖ ≤ (K_M * h_max + 1) * ‖x - y‖ → ‖D w - D y‖ ≤ ε' := by
      intro w hwCl hwDist
      have hLt : dist w y < δ := by
        rw [dist_eq_norm]
        have h1 : ‖x - y‖ < δ / C_seg := hxyR.trans_le (min_le_left _ _)
        have hLe : K_M * h_max + 1 < C_seg := by
          rw [hC_seg_eq]
          nlinarith [hK_M_pos, hMaxNonneg]
        calc ‖w - y‖ ≤ (K_M * h_max + 1) * ‖x - y‖ := hwDist
          _ ≤ C_seg * ‖x - y‖ := mul_le_mul_of_nonneg_right hLe.le (norm_nonneg _)
          _ < C_seg * (δ / C_seg) := mul_lt_mul_of_pos_left h1 hC_seg_pos
          _ = δ := by field_simp [hC_seg_pos.ne']
      rw [← dist_eq_norm]
      exact (hδB hwCl hLt).le
    have hB1 : ‖F y - F y_in - D y (y - y_in)‖ ≤ ε' * ‖y - y_in‖ := by
      refine mvt_segment_bound hc hFCont hFD_open (subset_closure hy_in_tube) hy hSeg1 fun t ht ↦ ?_
      apply hCloseBall (subset_closure (hSeg1 t ht))
      have hDistW : ‖(y_in + t • (y - y_in)) - y‖ = (1 - t) * ‖y_in - y‖ := by
        rw [show y_in + t • (y - y_in) - y = (1 - t) • (y_in - y) from by module,
          norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
      rw [hDistW]
      calc (1 - t) * ‖y_in - y‖ ≤ 1 * ‖y_in - y‖ := mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _)
        _ = ‖y_in - y‖ := one_mul _
        _ ≤ (K_M * h_max) * ‖x - y‖ := hYInNorm
        _ ≤ (K_M * h_max + 1) * ‖x - y‖ := by nlinarith [norm_nonneg (x - y)]
    have hB2 : ‖F x_in - F y_in - D y (x_in - y_in)‖ ≤ ε' * ‖x_in - y_in‖ := by
      refine mvt_segment_bound hc hFCont hFD_open (subset_closure hy_in_tube) (subset_closure hx_in_tube)
        hSeg2 fun t ht ↦ ?_
      apply hCloseBall (subset_closure (hSeg2 t ht))
      calc ‖(y_in + t • (x_in - y_in)) - y‖
          = ‖(y_in - y) + t • (x_in - y_in)‖ := by rw [add_sub_right_comm]
        _ ≤ ‖y_in - y‖ + ‖t • (x_in - y_in)‖ := norm_add_le _ _
        _ = ‖y_in - y‖ + t * ‖x_in - y_in‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
        _ ≤ ‖y_in - y‖ + 1 * ‖x_in - y_in‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg _))
        _ = ‖y_in - y‖ + ‖x_in - y_in‖ := by rw [one_mul]
        _ ≤ (K_M * h_max) * ‖x - y‖ + ‖x - y‖ := add_le_add hYInNorm hXInYIn
        _ = (K_M * h_max + 1) * ‖x - y‖ := by ring
    have hB3 : ‖F x - F x_in - D y (x - x_in)‖ ≤ ε' * ‖x - x_in‖ := by
      refine mvt_segment_bound hc hFCont hFD_open (subset_closure hx_in_tube) hx hSeg3 fun t ht ↦ ?_
      apply hCloseBall (subset_closure (hSeg3 t ht))
      have hDistW : ‖(x_in + t • (x - x_in)) - y‖ = ‖(x - y) - (1 - t) • (x - x_in)‖ := by
        congr 1; module
      rw [hDistW]
      calc ‖(x - y) - (1 - t) • (x - x_in)‖
          ≤ ‖x - y‖ + ‖(1 - t) • (x - x_in)‖ := norm_sub_le _ _
        _ = ‖x - y‖ + (1 - t) * ‖x - x_in‖ := by rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
        _ ≤ ‖x - y‖ + 1 * ‖x - x_in‖ := add_le_add le_rfl (mul_le_mul_of_nonneg_right (by linarith [ht.1]) (norm_nonneg _))
        _ = ‖x - y‖ + ‖x - x_in‖ := by rw [one_mul]
        _ ≤ ‖x - y‖ + (K_M * h_max) * ‖x - y‖ := add_le_add le_rfl hXXInNorm
        _ = (K_M * h_max + 1) * ‖x - y‖ := by
          rw [add_comm (‖x - y‖), ← add_one_mul]
    have hSplit : F x - F y - D y (x - y) =
        -(F y - F y_in - D y (y - y_in)) +
          (F x_in - F y_in - D y (x_in - y_in)) +
          (F x - F x_in - D y (x - x_in)) := by
      rw [map_sub, map_sub, map_sub, map_sub]
      abel
    have hMain : ‖F x - F y - D y (x - y)‖ < ε * ‖x - y‖ := by
      rw [hSplit]
      calc ‖-(F y - F y_in - D y (y - y_in)) +
              (F x_in - F y_in - D y (x_in - y_in)) +
              (F x - F x_in - D y (x - x_in))‖
          ≤ ‖-(F y - F y_in - D y (y - y_in)) + (F x_in - F y_in - D y (x_in - y_in))‖ +
              ‖F x - F x_in - D y (x - x_in)‖ := norm_add_le _ _
        _ ≤ (‖-(F y - F y_in - D y (y - y_in))‖ + ‖F x_in - F y_in - D y (x_in - y_in)‖) +
              ‖F x - F x_in - D y (x - x_in)‖ := add_le_add (norm_add_le _ _) le_rfl
        _ = ‖F y - F y_in - D y (y - y_in)‖ +
              ‖F x_in - F y_in - D y (x_in - y_in)‖ +
              ‖F x - F x_in - D y (x - x_in)‖ := by rw [norm_neg]
        _ ≤ ε' * ‖y - y_in‖ + ε' * ‖x_in - y_in‖ + ε' * ‖x - x_in‖ :=
            add_le_add (add_le_add hB1 hB2) hB3
        _ ≤ ε' * ((K_M * h_max) * ‖x - y‖) + ε' * ‖x - y‖ + ε' * ((K_M * h_max) * ‖x - y‖) := by
            refine add_le_add (add_le_add ?_ ?_) ?_
            · refine mul_le_mul_of_nonneg_left ?_ hε'.le
              rw [norm_sub_rev]; exact hYInNorm
            · exact mul_le_mul_of_nonneg_left hXInYIn hε'.le
            · exact mul_le_mul_of_nonneg_left hXXInNorm hε'.le
        _ = ε' * ((K_M * h_max) * ‖x - y‖ + ‖x - y‖ + (K_M * h_max) * ‖x - y‖) := by
            ring
        _ < ε' * (C_seg * ‖x - y‖) := by
            refine mul_lt_mul_of_pos_left ?_ hε'
            rw [hC_seg_eq]
            nlinarith [hNormPos]
        _ = ε * ‖x - y‖ := by rw [hε'_eq]; field_simp [hC_seg_pos.ne']
    rw [norm_mul, norm_inv, norm_norm, norm_norm, mul_comm, ← div_eq_mul_inv, div_lt_iff₀ hNormPos]
    exact hMain

/-- A `ClosedPatchJets` of order `k ≥ 1` on `liftedTube h` whose `value` agrees with `F` on
`liftedClosedTube h` upgrades to `ContDiffOn ℝ 1 F (liftedClosedTube h)`. -/
theorem contDiffOn_one_of_closedPatchJets {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {F : Cartesian → G} {k : ℕ} (hk : 1 ≤ k)
    (J : ClosedPatchJets (liftedTube h) F k)
    (hVal : EqOn J.value F (liftedClosedTube h)) :
    ContDiffOn ℝ 1 F (liftedClosedTube h) := by
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hCl : closure (liftedTube h) = liftedClosedTube h :=
    (liftedClosedTube_eq_closure hc hp).symm
  have hUniqueCl : UniqueDiffOn ℝ (liftedClosedTube h) :=
    uniqueDiffOn_liftedClosedTube hc hp (hh.differentiable one_ne_zero)
  let D : Cartesian → Cartesian →L[ℝ] G :=
    fun x ↦ continuousMultilinearCurryFin1 ℝ Cartesian G (J.jet 1 x)
  have hDCont : ContinuousOn D (liftedClosedTube h) := by
    rw [← hCl]
    exact (continuousMultilinearCurryFin1 ℝ Cartesian G).continuous.comp_continuousOn
      (J.continuous 1 hk)
  have hFCont : ContinuousOn F (liftedClosedTube h) := by
    refine ContinuousOn.congr ?_ hVal.symm
    rw [← hCl]
    exact ((continuous_eval_const (Fin.elim0 : Fin 0 → Cartesian)).comp_continuousOn
      (J.continuous 0 (Nat.zero_le k)))
  have hFD_open : ∀ x ∈ liftedTube h, HasFDerivAt F (D x) x := by
    intro x hx
    have hD1 : DifferentiableWithinAt ℝ F (liftedTube h) x :=
      ((J.contDiffOn.of_le (by exact_mod_cast hk)).differentiableOn one_ne_zero x hx)
    have hAt : HasFDerivAt F (fderivWithin ℝ F (liftedTube h) x) x :=
      hD1.hasFDerivWithinAt.hasFDerivAt (hOpenU.mem_nhds hx)
    have hEqD : D x = fderivWithin ℝ F (liftedTube h) x := by
      ext v
      dsimp only [D]
      have hSnoc : (Fin.snoc (0 : Fin 0 → Cartesian) v : Fin 1 → Cartesian) = fun _ ↦ v := by
        ext i; fin_cases i; rfl
      rw [continuousMultilinearCurryFin1_apply, hSnoc, J.agree 1 hk hx,
        iteratedFDerivWithin_one_apply (hOpenU.uniqueDiffWithinAt hx) (fun _ ↦ v)]
    exact hEqD ▸ hAt
  have hFD_closed : ∀ y ∈ liftedClosedTube h, HasFDerivWithinAt F (D y) (liftedClosedTube h) y :=
    fun _ hy ↦ hasFDerivWithinAt_liftedClosedTube_of_open hc hh hp hDCont hFCont hFD_open hy
  rw [← Nat.cast_one, show (1 : ℕ) = 0 + 1 from rfl, Nat.cast_succ,
    contDiffOn_succ_iff_fderivWithin hUniqueCl]
  refine ⟨fun y hy ↦ (hFD_closed y hy).differentiableWithinAt,
    fun h ↦ absurd h (by simp), ?_⟩
  rw [Nat.cast_zero, contDiffOn_zero]
  refine hDCont.congr fun y hy ↦ ?_
  exact (hFD_closed y hy).fderivWithin (hUniqueCl y hy)

/-- Two functions `ContinuousOn (liftedClosedTube h)` that agree a.e. on `liftedTube h` agree on
all of `liftedClosedTube h`. -/
theorem eqOn_liftedClosedTube_of_ae_eq {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z)
    {G : Type*} [TopologicalSpace G] [T2Space G]
    {f g : Cartesian → G}
    (hf : ContinuousOn f (liftedClosedTube h)) (hg : ContinuousOn g (liftedClosedTube h))
    (hAE : f =ᵐ[volume.restrict (liftedTube h)] g) :
    EqOn f g (liftedClosedTube h) := by
  have hOpenU : EqOn f g (liftedTube h) :=
    Measure.eqOn_open_of_ae_eq hAE (isOpen_liftedTube hc)
      (hf.mono subset_liftedClosedTube) (hg.mono subset_liftedClosedTube)
  have hCl : closure (liftedTube h) = liftedClosedTube h :=
    (liftedClosedTube_eq_closure hc hp).symm
  exact hOpenU.of_subset_closure hf hg subset_liftedClosedTube hCl.ge

/-- If `F : Cartesian → E` is continuous on `liftedClosedTube h` and equals `liftField L u` a.e. on
`liftedTube h`, then its periodization `u_cls := periodize (fun x ↦ if x ∈ liftedClosedTube h then F x else 0)`
satisfies `liftField L u_cls = F` everywhere on `liftedClosedTube h`. -/
theorem liftField_periodize_eqOn_of_ae_eq {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z)
    {E : Type*} [NormedAddCommGroup E]
    {F : Cartesian → E} (hF : ContinuousOn F (liftedClosedTube h))
    {u : PeriodicSpace L → E} (hAE : F =ᵐ[volume.restrict (liftedTube h)] liftField L u) :
    EqOn (liftField L (periodize (L := L) (fun x ↦ if x ∈ liftedClosedTube h then F x else 0)))
      F (liftedClosedTube h) := by
  have hL : (0 : ℝ) < L := Fact.out
  have hShiftEq (k : ℤ) : EqOn (fun x : Cartesian ↦ F (x + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]))
      F (liftedClosedTube h) := by
    have hShiftCont : ContinuousOn (fun x : Cartesian ↦ F (x + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]))
        (liftedClosedTube h) := by
      refine hF.comp (continuous_id.add continuous_const).continuousOn fun x hx ↦ ?_
      change periodicProjection L (x + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) ∈ closure (tube h)
      have hPrj : periodicProjection L (x + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) =
          periodicProjection L x := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection]
        · exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
            ⟨-k, by simp [zsmul_eq_mul]⟩)
      rwa [hPrj]
    refine eqOn_liftedClosedTube_of_ae_eq hc hp hShiftCont hF ?_
    let s : Cartesian := WithLp.toLp 2 ![0, 0, (k : ℝ) * L]
    have hPre : (· + s) ⁻¹' liftedTube h = liftedTube h := by
      ext x
      simpa [s, zsmul_eq_mul] using mem_liftedTube_zsmul k x
    have hPres : MeasurePreserving (· + s) (volume.restrict (liftedTube h))
        (volume.restrict (liftedTube h)) := by
      simpa only [hPre] using
        (measurePreserving_add_right volume s).restrict_preimage (isOpen_liftedTube hc).measurableSet
    have hF_shift : (fun x : Cartesian ↦ F (x + s)) =ᵐ[volume.restrict (liftedTube h)]
        fun x ↦ liftField L u (x + s) :=
      hPres.quasiMeasurePreserving.tendsto_ae.eventually hAE
    have hU_shift : (fun x : Cartesian ↦ liftField L u (x + s)) =ᵐ[volume.restrict (liftedTube h)]
        liftField L u := Filter.Eventually.of_forall fun x ↦ by
      simpa [s, zsmul_eq_mul] using liftField_periodic_zsmul u k x
    exact (hF_shift.trans hU_shift).trans hAE.symm
  intro x hx
  let x_cell : Cartesian := cellRep L (periodicProjection L x)
  have hxCell2 : x_cell 2 ∈ Ico 0 L := cellRep_two_mem (periodicProjection L x)
  have hEqMod : ((x_cell 2 : ℝ) : AddCircle L) = (x 2 : AddCircle L) := by
    rw [cellRep_two]
    exact AddCircle.coe_equivIco
  obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hEqMod)
  have hxShift : x_cell = x + WithLp.toLp 2 ![0, 0, (-k : ℝ) * L] := by
    ext i; fin_cases i
    · simp [x_cell, cellRep, periodicProjection]
    · simp [x_cell, cellRep, periodicProjection]
    · have hk' : (-k : ℝ) * L = x_cell 2 - x 2 := by
        have := hk; simp [zsmul_eq_mul] at this; linarith
      simp [hk']
  have hxCellCl : x_cell ∈ liftedClosedTube h := by
    change periodicProjection L x_cell ∈ closure (tube h)
    rw [periodicProjection_cellRep]; exact hx
  have hPerVal : liftField L (periodize (L := L)
      (fun y ↦ if y ∈ liftedClosedTube h then F y else 0)) x =
      liftField L (periodize (L := L)
        (fun y ↦ if y ∈ liftedClosedTube h then F y else 0)) x_cell := by
    rw [hxShift]
    simpa [zsmul_eq_mul] using
      (liftField_periodic_zsmul (periodize (L := L)
        (fun y ↦ if y ∈ liftedClosedTube h then F y else 0)) (-k) x).symm
  rw [hPerVal, liftField_periodize_of_mem _ hxCell2]
  split_ifs
  rw [hxShift]
  simpa only [Int.cast_neg, neg_mul] using hShiftEq (-k) hx

/-- Two continuous periodic functions on `liftedClosedTube h` that agree a.e. on
`fundamentalTube h` agree on all of `liftedClosedTube h`. -/
theorem eqOn_liftedClosedTube_of_ae_fundamentalTube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {G : Type*} [TopologicalSpace G] [T2Space G]
    {f g : Cartesian → G}
    (hf : ContinuousOn f (liftedClosedTube h)) (hg : ContinuousOn g (liftedClosedTube h))
    (hfPer : ∀ k : ℤ, ∀ x ∈ liftedTube h, f (x + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) = f x)
    (hgPer : ∀ k : ℤ, ∀ x ∈ liftedTube h, g (x + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) = g x)
    (hAE : f =ᵐ[volume.restrict (fundamentalTube h)] g) :
    EqOn f g (liftedClosedTube h) := by
  have hL : (0 : ℝ) < L := Fact.out
  have hCutEq : EqOn f g (cutTube h) :=
    Measure.eqOn_open_of_ae_eq
      (ae_restrict_of_ae_restrict_of_subset (cutTube_subset_fundamentalTube h) hAE)
      (isOpen_cutTube hc)
      (hf.mono (fun x hx ↦ subset_liftedClosedTube (cutTube_subset_fundamentalTube h hx).1))
      (hg.mono (fun x hx ↦ subset_liftedClosedTube (cutTube_subset_fundamentalTube h hx).1))
  have hOpenU : IsOpen (liftedTube h) := isOpen_liftedTube hc
  have hTubeEq : EqOn f g (liftedTube h) := by
    intro y hy
    let k : ℤ := ⌊y 2 / L⌋
    let y0 : Cartesian := y + WithLp.toLp 2 ![0, 0, (-k : ℝ) * L]
    have hy0Tube : y0 ∈ liftedTube h := by
      simpa [y0, zsmul_eq_mul] using (mem_liftedTube_zsmul (-k) y).mpr hy
    have hy0_range : y0 2 ∈ Ico 0 L := by
      have h1 : (k : ℝ) * L ≤ y 2 := (le_div_iff₀ hL).mp (Int.floor_le (y 2 / L))
      have h2 : y 2 < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (y 2 / L))
      have hy02 : y0 2 = y 2 - (k : ℝ) * L := by simp [y0]; ring
      rw [hy02]
      exact ⟨by linarith, by linarith⟩
    have hy0Eq : f y0 = g y0 := by
      rcases eq_or_lt_of_le hy0_range.1 with h0 | hPos
      · obtain ⟨δ, hδ, hBall⟩ := Metric.mem_nhds_iff.mp (hOpenU.mem_nhds hy0Tube)
        let r : ℕ → ℝ := fun n ↦ min (δ / 2) (L / 2) / ((n : ℝ) + 1)
        let seq : ℕ → Cartesian := fun n ↦ y0 + WithLp.toLp 2 ![0, 0, r n]
        have hrPos (n : ℕ) : 0 < r n := div_pos (lt_min (half_pos hδ) (half_pos hL)) (by positivity)
        have hrLtL (n : ℕ) : r n < L := by
          have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          have h2 : r n ≤ min (δ / 2) (L / 2) := div_le_self (lt_min (half_pos hδ) (half_pos hL)).le h1
          exact h2.trans_lt ((min_le_right _ _).trans_lt (half_lt_self hL))
        have hSeqCut (n : ℕ) : seq n ∈ cutTube h := by
          refine ⟨hBall (Metric.mem_ball.mpr ?_), ?_⟩
          · rw [dist_eq_norm, show seq n - y0 = WithLp.toLp 2 ![0, 0, r n] from by simp [seq],
              EuclideanSpace.norm_eq]
            rw [show ∑ i : Fin 3, ‖(WithLp.toLp 2 ![0, 0, r n] : Cartesian) i‖ ^ 2 = r n ^ 2 by
              simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]]
            rw [Real.sqrt_sq (hrPos n).le]
            have h1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
            have h2 : r n ≤ δ / 2 := (div_le_self (lt_min (half_pos hδ) (half_pos hL)).le h1).trans
              (min_le_left _ _)
            linarith
          · have hSeq2 : (seq n) 2 = r n := by simp [seq, ← h0]
            show seq n ∈ {x : Cartesian | x 2 ∈ Ioo 0 L}
            rw [Set.mem_ofPred_eq, hSeq2]
            exact ⟨hrPos n, hrLtL n⟩
        have hSeqEq (n : ℕ) : f (seq n) = g (seq n) := hCutEq (hSeqCut n)
        have hTend : Filter.Tendsto seq Filter.atTop (𝓝[liftedClosedTube h] y0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, Filter.Eventually.of_forall fun n ↦ subset_liftedClosedTube (hSeqCut n).1⟩
          have hR_tend : Filter.Tendsto r Filter.atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop
              (Filter.tendsto_atTop_add_const_right Filter.atTop 1 tendsto_natCast_atTop_atTop)
          have hVec_tend : Filter.Tendsto (fun n ↦ WithLp.toLp 2 ![0, 0, r n] : ℕ → Cartesian)
              Filter.atTop (𝓝 0) := by
            have hPi : Filter.Tendsto (fun n ↦ ![0, 0, r n] : ℕ → Fin 3 → ℝ)
                Filter.atTop (𝓝 0) := by
              rw [tendsto_pi_nhds]
              intro i; fin_cases i
              · simp only [Pi.zero_apply]; exact tendsto_const_nhds
              · simp only [Pi.zero_apply]; exact tendsto_const_nhds
              · simp only [Pi.zero_apply]; exact hR_tend
            exact ((PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).continuousAt.tendsto).comp hPi
          simpa [seq] using tendsto_const_nhds.add hVec_tend
        exact tendsto_nhds_unique ((hf y0 (subset_liftedClosedTube hy0Tube)).tendsto.comp hTend)
          (((hg y0 (subset_liftedClosedTube hy0Tube)).tendsto.comp hTend).congr'
            (Filter.Eventually.of_forall fun n ↦ (hSeqEq n).symm))
      · exact hCutEq ⟨hy0Tube, hPos, hy0_range.2⟩
    have hfY : f y0 = f y := by
      simpa [y0] using hfPer (-k) y hy
    have hgY : g y0 = g y := by
      simpa [y0] using hgPer (-k) y hy
    rw [← hfY, ← hgY, hy0Eq]
  have hCl : closure (liftedTube h) = liftedClosedTube h :=
    (liftedClosedTube_eq_closure hc hp).symm
  exact hTubeEq.of_subset_closure hf hg subset_liftedClosedTube hCl.ge

private theorem continuous_rotateCartesian (θ : ℝ) : Continuous (rotateCartesian θ) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).sub
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
  · exact ((continuous_const.mul (PiLp.continuous_apply 2 _ 0)).add
      (continuous_const.mul (PiLp.continuous_apply 2 _ 1)))
  · exact PiLp.continuous_apply 2 _ 2

private theorem continuous_reflectCartesian :
    Continuous (fun x : Cartesian ↦ WithLp.toLp 2 ![x 0, -x 1, x 2]) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 3 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact PiLp.continuous_apply 2 _ 0
  · exact (PiLp.continuous_apply 2 _ 1).neg
  · exact PiLp.continuous_apply 2 _ 2

private theorem liftedClosedTube_rotateCartesian {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) (θ : ℝ) {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    rotateCartesian θ x ∈ liftedClosedTube h := by
  rw [mem_liftedClosedTube_iff_definingFunction_le hc hp] at hx ⊢
  rw [tubeDefiningFunction]
  have hx0 : (rotateCartesian θ x) 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := rfl
  have hx1 : (rotateCartesian θ x) 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := rfl
  have hx2 : (rotateCartesian θ x) 2 = x 2 := rfl
  have hEq : (rotateCartesian θ x) 0 ^ 2 + (rotateCartesian θ x) 1 ^ 2 -
      liftCircle L h ((rotateCartesian θ x) 2) ^ 2 = tubeDefiningFunction h x := by
    rw [hx0, hx1, hx2, tubeDefiningFunction]
    ring_nf
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [hEq]
  exact hx

private theorem liftedClosedTube_reflectCartesian {L : ℝ} {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {x : Cartesian} (hx : x ∈ liftedClosedTube h) :
    WithLp.toLp 2 ![x 0, -x 1, x 2] ∈ liftedClosedTube h := by
  rw [mem_liftedClosedTube_iff_definingFunction_le hc hp] at hx ⊢
  simpa [tubeDefiningFunction] using hx

/-- Almost-everywhere equivariance on `tube h` upgrades to pointwise equivariance on
`closure (tube h)` when `liftField L u` is continuous on `liftedClosedTube h`. -/
theorem velocityO2EquivariantOn_of_ae_continuous {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {u : Velocity L}
    (hCont : ContinuousOn (liftField L u) (liftedClosedTube h))
    (hAE : VelocityEquivariantAE h u) :
    VelocityO2EquivariantOn (closure (tube h)) u := by
  have hPres := measurePreserving_periodicProjection_tube hc
  have hRot : ∀ θ : ℝ, ∀ x ∈ liftedClosedTube h,
      liftField L u (rotateCartesian θ x) = rotateCartesian θ (liftField L u x) := by
    intro θ x hx
    refine eqOn_liftedClosedTube_of_ae_fundamentalTube hc hp
      (hCont.comp (continuous_rotateCartesian θ).continuousOn
        (fun y hy ↦ liftedClosedTube_rotateCartesian hc hp θ hy))
      ((continuous_rotateCartesian θ).comp_continuousOn hCont)
      (fun k y _ ↦ ?_) (fun k y _ ↦ ?_) ?_ hx
    · have hEq : rotateCartesian θ (y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) =
          rotateCartesian θ y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L] := by
        ext i; fin_cases i <;> simp [rotateCartesian]
      dsimp only [Function.comp_apply]
      rw [hEq]
      simpa [zsmul_eq_mul] using liftField_periodic_zsmul u k (rotateCartesian θ y)
    · simpa [zsmul_eq_mul] using congrArg (rotateCartesian θ) (liftField_periodic_zsmul u k y)
    · filter_upwards [hPres.quasiMeasurePreserving.tendsto_ae.eventually (hAE.1 (θ : Real.Angle))]
        with y hy
      have hPrj : periodicProjection L (rotateCartesian θ y) =
          periodicRotation L (θ : Real.Angle) (periodicProjection L y) := by
        rw [periodicRotation_real]
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, rotateCartesian, rotateTransverse]
        · rfl
      have hRotApp : (rotation (θ : Real.Angle)) (liftField L u y) =
          rotateCartesian θ (liftField L u y) := by
        ext i; fin_cases i <;> rfl
      change liftField L u (rotateCartesian θ y) = rotateCartesian θ (liftField L u y)
      rw [← hRotApp]
      simpa [liftField, hPrj] using hy
  have hRefl : ∀ x ∈ liftedClosedTube h,
      liftField L u (WithLp.toLp 2 ![x 0, -x 1, x 2]) =
        WithLp.toLp 2 ![(liftField L u x) 0, -(liftField L u x) 1, (liftField L u x) 2] := by
    intro x hx
    refine eqOn_liftedClosedTube_of_ae_fundamentalTube hc hp
      (hCont.comp continuous_reflectCartesian.continuousOn
        (fun y hy ↦ liftedClosedTube_reflectCartesian hc hp hy))
      (continuous_reflectCartesian.continuousOn.comp hCont (fun _ _ ↦ mem_univ _))
      (fun k y _ ↦ ?_) (fun k y _ ↦ ?_) ?_ hx
    · have hEq : WithLp.toLp 2 ![(y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) 0,
            -(y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) 1,
            (y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) 2] =
          WithLp.toLp 2 ![y 0, -y 1, y 2] + WithLp.toLp 2 ![0, 0, (k : ℝ) * L] := by
        ext i; fin_cases i <;> simp
      dsimp only [Function.comp_apply]
      rw [hEq]
      simpa [zsmul_eq_mul] using liftField_periodic_zsmul u k (WithLp.toLp 2 ![y 0, -y 1, y 2])
    · simpa [zsmul_eq_mul] using congrArg (fun v : Cartesian ↦ WithLp.toLp 2 ![v 0, -v 1, v 2])
        (liftField_periodic_zsmul u k y)
    · filter_upwards [hPres.quasiMeasurePreserving.tendsto_ae.eventually hAE.2] with y hy
      have hPrj : periodicProjection L (WithLp.toLp 2 ![y 0, -y 1, y 2]) =
          periodicReflection L (periodicProjection L y) := by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl
      have hRefApp : reflection (liftField L u y) =
          WithLp.toLp 2 ![(liftField L u y) 0, -(liftField L u y) 1, (liftField L u y) 2] := by
        ext i; fin_cases i <;> rfl
      change liftField L u (WithLp.toLp 2 ![y 0, -y 1, y 2]) = reflection (liftField L u y)
      simpa [liftField, hPrj] using hy
  intro p hpCl
  let x : Cartesian := cellRep L p
  have hPrj : periodicProjection L x = p := periodicProjection_cellRep p
  have hxCl : x ∈ liftedClosedTube h := by
    change periodicProjection L x ∈ closure (tube h)
    rwa [hPrj]
  refine ⟨fun θ ↦ ?_, ?_⟩
  · have hEqP : (rotateTransverse θ p.1, p.2) = periodicProjection L (rotateCartesian θ x) := by
      rw [← hPrj]
      apply Prod.ext
      · ext i; fin_cases i <;> simp [periodicProjection, rotateCartesian, rotateTransverse]
      · rfl
    rw [hEqP]
    simpa [liftField, hPrj] using hRot θ x hxCl
  · have hEqP : (WithLp.toLp 2 ![p.1 0, -p.1 1], p.2) =
        periodicProjection L (WithLp.toLp 2 ![x 0, -x 1, x 2]) := by
      rw [← hPrj]
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · rfl
    rw [hEqP]
    simpa [liftField, hPrj] using hRefl x hxCl

/-- Almost-everywhere scalar invariance on `tube h` upgrades to pointwise invariance on
`closure (tube h)` when `liftField L q` is continuous on `liftedClosedTube h`. -/
theorem scalarO2InvariantOn_of_ae_continuous {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {q : Pressure L}
    (hCont : ContinuousOn (liftField L q) (liftedClosedTube h))
    (hAE : ScalarInvariantAE h q) :
    ScalarO2InvariantOn (closure (tube h)) q := by
  have hPres := measurePreserving_periodicProjection_tube hc
  have hRot : ∀ θ : ℝ, ∀ x ∈ liftedClosedTube h,
      liftField L q (rotateCartesian θ x) = liftField L q x := by
    intro θ x hx
    refine eqOn_liftedClosedTube_of_ae_fundamentalTube hc hp
      (hCont.comp (continuous_rotateCartesian θ).continuousOn
        (fun y hy ↦ liftedClosedTube_rotateCartesian hc hp θ hy))
      hCont
      (fun k y _ ↦ ?_) (fun k y _ ↦ ?_) ?_ hx
    · have hEq : rotateCartesian θ (y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) =
          rotateCartesian θ y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L] := by
        ext i; fin_cases i <;> simp [rotateCartesian]
      dsimp only [Function.comp_apply]
      rw [hEq]
      simpa [zsmul_eq_mul] using liftField_periodic_zsmul q k (rotateCartesian θ y)
    · simpa [zsmul_eq_mul] using liftField_periodic_zsmul q k y
    · filter_upwards [hPres.quasiMeasurePreserving.tendsto_ae.eventually (hAE.1 (θ : Real.Angle))]
        with y hy
      have hPrj : periodicProjection L (rotateCartesian θ y) =
          periodicRotation L (θ : Real.Angle) (periodicProjection L y) := by
        rw [periodicRotation_real]
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, rotateCartesian, rotateTransverse]
        · rfl
      simpa [liftField, hPrj] using hy
  have hRefl : ∀ x ∈ liftedClosedTube h,
      liftField L q (WithLp.toLp 2 ![x 0, -x 1, x 2]) = liftField L q x := by
    intro x hx
    refine eqOn_liftedClosedTube_of_ae_fundamentalTube hc hp
      (hCont.comp continuous_reflectCartesian.continuousOn
        (fun y hy ↦ liftedClosedTube_reflectCartesian hc hp hy))
      hCont
      (fun k y _ ↦ ?_) (fun k y _ ↦ ?_) ?_ hx
    · have hEq : WithLp.toLp 2 ![(y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) 0,
            -(y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) 1,
            (y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) 2] =
          WithLp.toLp 2 ![y 0, -y 1, y 2] + WithLp.toLp 2 ![0, 0, (k : ℝ) * L] := by
        ext i; fin_cases i <;> simp
      dsimp only [Function.comp_apply]
      rw [hEq]
      simpa [zsmul_eq_mul] using liftField_periodic_zsmul q k (WithLp.toLp 2 ![y 0, -y 1, y 2])
    · simpa [zsmul_eq_mul] using liftField_periodic_zsmul q k y
    · filter_upwards [hPres.quasiMeasurePreserving.tendsto_ae.eventually hAE.2] with y hy
      have hPrj : periodicProjection L (WithLp.toLp 2 ![y 0, -y 1, y 2]) =
          periodicReflection L (periodicProjection L y) := by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl
      simpa [liftField, hPrj] using hy
  intro p hpCl
  let x : Cartesian := cellRep L p
  have hPrj : periodicProjection L x = p := periodicProjection_cellRep p
  have hxCl : x ∈ liftedClosedTube h := by
    change periodicProjection L x ∈ closure (tube h)
    rwa [hPrj]
  refine ⟨fun θ ↦ ?_, ?_⟩
  · have hEqP : (rotateTransverse θ p.1, p.2) = periodicProjection L (rotateCartesian θ x) := by
      rw [← hPrj]
      apply Prod.ext
      · ext i; fin_cases i <;> simp [periodicProjection, rotateCartesian, rotateTransverse]
      · rfl
    rw [hEqP]
    simpa [liftField, hPrj] using hRot θ x hxCl
  · have hEqP : (WithLp.toLp 2 ![p.1 0, -p.1 1], p.2) =
        periodicProjection L (WithLp.toLp 2 ![x 0, -x 1, x 2]) := by
      rw [← hPrj]
      apply Prod.ext
      · ext i; fin_cases i <;> rfl
      · rfl
    rw [hEqP]
    simpa [liftField, hPrj] using hRefl x hxCl

end ClosedTubeRegularity

section PeriodicDataBridges

/-- Given `d : Pressure L` with `HasClosedTubeHolder L h (m + 1) ν d` and
`ScalarO2InvariantOn (closure (tube h)) d`, construct the periodic extension `gradD : Velocity L`
of `gradientWithin (liftField L d) (liftedTube h)`, together with its closed-tube continuity,
`HasClosedTubeHolder` bound, and `O(2)` equivariance. -/
theorem exists_gradD_of_hasClosedTubeHolder {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {m : ℕ} {ν : ℝ} {d : Pressure L}
    (hd : HasClosedTubeHolder L h (m + 1) ν d)
    (hdInv : ScalarO2InvariantOn (closure (tube h)) d) :
    ∃ gradD : Velocity L,
      EqOn (liftField L gradD) (gradientWithin (liftField L d) (liftedTube h)) (liftedTube h) ∧
      ContinuousOn (liftField L gradD) (liftedClosedTube h) ∧
      HasClosedTubeHolder L h m ν gradD ∧
      closedTubeHolderNorm L h m ν gradD ≤ closedTubeHolderNorm L h (m + 1) ν d ∧
      VelocityO2EquivariantOn (closure (tube h)) gradD := by
  have hHolder : HolderData (liftedTube h) (gradientWithin (liftField L d) (liftedTube h)) m ν
      (closedTubeHolderNorm L h (m + 1) ν d) :=
    holderData_gradientWithin_of_hasClosedTubeHolder hd
  obtain ⟨Jg, Mg, Hg, hBg, hSumg⟩ := hHolder
  have hCl : closure (liftedTube h) = liftedClosedTube h :=
    (liftedClosedTube_eq_closure hc hp).symm
  let gCont : Cartesian → Cartesian := Jg.value
  have hgCont : ContinuousOn gCont (liftedClosedTube h) := by
    rw [← hCl]
    exact (continuous_eval_const (Fin.elim0 : Fin 0 → Cartesian)).comp_continuousOn
      (Jg.continuous 0 (Nat.zero_le m))
  have hgEqOpen : EqOn gCont (gradientWithin (liftField L d) (liftedTube h)) (liftedTube h) :=
    fun x hx ↦ Jg.value_eq hx
  have hgPer : ∀ k : ℤ, ∀ x ∈ liftedTube h,
      gCont (x + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) = gCont x := by
    intro k x hx
    have hxS : x + WithLp.toLp 2 ![0, 0, (k : ℝ) * L] ∈ liftedTube h := by
      simpa [zsmul_eq_mul] using (mem_liftedTube_zsmul k x).mpr hx
    rw [hgEqOpen hxS, hgEqOpen hx]
    have hOpenU := isOpen_liftedTube hc
    rw [gradientWithin, gradientWithin, fderivWithin_of_isOpen hOpenU hx,
      fderivWithin_of_isOpen hOpenU hxS]
    exact congrArg (InnerProductSpace.toDual ℝ Cartesian).symm
      (by simpa [zsmul_eq_mul] using liftField_fderiv_periodic_zsmul d k x)
  have hgShiftClosed : ∀ k : ℤ, ∀ x ∈ liftedClosedTube h,
      gCont (x + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) = gCont x := by
    intro k x hx
    have hShiftCont : ContinuousOn (fun y : Cartesian ↦ gCont (y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]))
        (liftedClosedTube h) := by
      refine hgCont.comp (continuous_id.add continuous_const).continuousOn fun y hy ↦ ?_
      change periodicProjection L (y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) ∈ closure (tube h)
      have hPrj : periodicProjection L (y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]) =
          periodicProjection L y := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection]
        · exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
            ⟨-k, by simp [zsmul_eq_mul]⟩)
      rwa [hPrj]
    have hEqU : EqOn (fun y : Cartesian ↦ gCont (y + WithLp.toLp 2 ![0, 0, (k : ℝ) * L]))
        gCont (liftedTube h) := fun y hy ↦ hgPer k y hy
    exact hEqU.of_subset_closure hShiftCont hgCont subset_liftedClosedTube hCl.ge hx
  let gradD : Velocity L := periodize (L := L) (fun x ↦ if x ∈ liftedClosedTube h then gCont x else 0)
  have hLiftEq : EqOn (liftField L gradD) gCont (liftedClosedTube h) := by
    intro x hx
    let x_cell : Cartesian := cellRep L (periodicProjection L x)
    have hxCell2 : x_cell 2 ∈ Ico 0 L := cellRep_two_mem (periodicProjection L x)
    have hEqMod : ((x_cell 2 : ℝ) : AddCircle L) = (x 2 : AddCircle L) := by
      rw [cellRep_two]
      exact AddCircle.coe_equivIco
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hEqMod)
    have hxShift : x_cell = x + WithLp.toLp 2 ![0, 0, (-k : ℝ) * L] := by
      ext i; fin_cases i
      · simp [x_cell, cellRep, periodicProjection]
      · simp [x_cell, cellRep, periodicProjection]
      · have hk' : (-k : ℝ) * L = x_cell 2 - x 2 := by
          have := hk; simp [zsmul_eq_mul] at this; linarith
        simp [hk']
    have hxCellCl : x_cell ∈ liftedClosedTube h := by
      change periodicProjection L x_cell ∈ closure (tube h)
      rw [periodicProjection_cellRep]; exact hx
    have hPerVal : liftField L gradD x = liftField L gradD x_cell := by
      rw [hxShift]
      simpa [zsmul_eq_mul] using (liftField_periodic_zsmul gradD (-k) x).symm
    rw [hPerVal, liftField_periodize_of_mem _ hxCell2]
    split_ifs
    rw [hxShift]
    simpa only [Int.cast_neg, neg_mul] using hgShiftClosed (-k) x hx
  have hLiftOpen : EqOn (liftField L gradD) (gradientWithin (liftField L d) (liftedTube h)) (liftedTube h) :=
    fun x hx ↦ (hLiftEq (subset_liftedClosedTube hx)).trans (hgEqOpen hx)
  have hGradCont : ContinuousOn (liftField L gradD) (liftedClosedTube h) :=
    hgCont.congr hLiftEq
  let Jgrad : ClosedPatchJets (liftedTube h) (liftField L gradD) m :=
    Jg.transfer hLiftOpen.symm
  have hValGrad : EqOn Jgrad.value (liftField L gradD) (liftedClosedTube h) := by
    intro x hx
    exact (hLiftEq hx).symm
  have hBgGrad : Jgrad.HolderBound ν Mg Hg := ⟨hBg.1, hBg.2, hBg.3, hBg.4⟩
  have hHasGrad : HasClosedTubeHolder L h m ν gradD :=
    ⟨Jgrad, hValGrad, Mg, Hg, hBgGrad⟩
  have hNormLe : closedTubeHolderNorm L h m ν gradD ≤ closedTubeHolderNorm L h (m + 1) ν d :=
    closedTubeHolderNorm_le_of_holderData Jgrad hValGrad ⟨Mg, Hg, hBgGrad, hSumg⟩
  -- `O(2)` equivariance on `closure (tube h)` by differentiating `d`-invariance on `liftedTube h`
  have hdOpen : ContDiffOn ℝ 1 (liftField L d) (liftedTube h) := by
    obtain ⟨Jd, _hVd, _Md, _Hd, _hBd⟩ := hd
    exact Jd.contDiffOn.of_le (by norm_num)
  have hOpenU := isOpen_liftedTube hc
  have hdDiff : ∀ x ∈ liftedTube h, DifferentiableAt ℝ (liftField L d) x := fun x hx ↦
    (hdOpen.differentiableOn one_ne_zero x hx).differentiableAt (hOpenU.mem_nhds hx)
  have hRotTube : ∀ θ : ℝ, ∀ x ∈ liftedTube h, rotateCartesian θ x ∈ liftedTube h := by
    intro θ x hx
    change ‖(periodicProjection L (rotateCartesian θ x)).1‖ < h (periodicProjection L (rotateCartesian θ x)).2
    have hNorm : ‖(periodicProjection L (rotateCartesian θ x)).1‖ = ‖(periodicProjection L x).1‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1
      dsimp [periodicProjection, rotateCartesian]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, sq_abs]
      nlinarith [Real.cos_sq_add_sin_sq θ]
    have hZ : (periodicProjection L (rotateCartesian θ x)).2 = (periodicProjection L x).2 := rfl
    rw [hNorm, hZ]; exact hx
  have hReflTube : ∀ x ∈ liftedTube h, WithLp.toLp 2 ![x 0, -x 1, x 2] ∈ liftedTube h := by
    intro x hx
    change ‖(periodicProjection L (WithLp.toLp 2 ![x 0, -x 1, x 2])).1‖ <
      h (periodicProjection L (WithLp.toLp 2 ![x 0, -x 1, x 2])).2
    have hNorm : ‖(periodicProjection L (WithLp.toLp 2 ![x 0, -x 1, x 2])).1‖ =
        ‖(periodicProjection L x).1‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      congr 1; simp [Fin.sum_univ_two, periodicProjection, Real.norm_eq_abs, sq_abs]
    have hZ : (periodicProjection L (WithLp.toLp 2 ![x 0, -x 1, x 2])).2 =
        (periodicProjection L x).2 := rfl
    rw [hNorm, hZ]; exact hx
  have hRotOpen : ∀ θ : ℝ, EqOn (fun x : Cartesian ↦ gCont (rotateCartesian θ x))
      (fun x ↦ rotateCartesian θ (gCont x)) (liftedTube h) := by
    intro θ x hx
    dsimp only
    rw [hgEqOpen (hRotTube θ x hx), hgEqOpen hx]
    let R_lin : Cartesian →L[ℝ] Cartesian :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ match i with
          | 0 => Real.cos θ • EuclideanSpace.proj 0 - Real.sin θ • EuclideanSpace.proj 1
          | 1 => Real.sin θ • EuclideanSpace.proj 0 + Real.cos θ • EuclideanSpace.proj 1
          | 2 => EuclideanSpace.proj 2)
    have hR_eq : (R_lin : Cartesian → Cartesian) = rotateCartesian θ := by
      ext y i; fin_cases i <;> simp [R_lin, rotateCartesian]
    have hIso : ∀ u v : Cartesian, ⟪R_lin u, R_lin v⟫_ℝ = ⟪u, v⟫_ℝ := by
      intro u v
      have hR0 (z : Cartesian) : R_lin z 0 = Real.cos θ * z 0 - Real.sin θ * z 1 := by rw [hR_eq]; rfl
      have hR1 (z : Cartesian) : R_lin z 1 = Real.sin θ * z 0 + Real.cos θ * z 1 := by rw [hR_eq]; rfl
      have hR2 (z : Cartesian) : R_lin z 2 = z 2 := by rw [hR_eq]; rfl
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three]
      rw [hR0 u, hR1 u, hR2 u, hR0 v, hR1 v, hR2 v]
      linear_combination (v 0 * u 0 + v 1 * u 1) * Real.cos_sq_add_sin_sq θ
    have hSurj : ∀ w : Cartesian, ∃ v : Cartesian, R_lin v = w := by
      intro w
      refine ⟨rotateCartesian (-θ) w, ?_⟩
      rw [hR_eq]
      ext i; fin_cases i
      · simp [rotateCartesian, Real.cos_neg, Real.sin_neg]
        linear_combination w 0 * Real.cos_sq_add_sin_sq θ
      · simp [rotateCartesian, Real.cos_neg, Real.sin_neg]
        linear_combination w 1 * Real.cos_sq_add_sin_sq θ
      · simp [rotateCartesian]
    have hInvOn : ∀ y ∈ liftedTube h, liftField L d (R_lin y) = liftField L d y := by
      intro y hy
      rw [hR_eq]
      have hPrj : periodicProjection L (rotateCartesian θ y) =
          (rotateTransverse θ (periodicProjection L y).1, (periodicProjection L y).2) := by
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, rotateCartesian, rotateTransverse]
        · rfl
      change d (periodicProjection L (rotateCartesian θ y)) = d (periodicProjection L y)
      rw [hPrj]
      exact (hdInv (periodicProjection L y) (subset_closure hy)).1 θ
    have hFderivEq : fderiv ℝ (fun y ↦ liftField L d (R_lin y)) x = fderiv ℝ (liftField L d) x := by
      have hEv : (fun y ↦ liftField L d (R_lin y)) =ᶠ[𝓝 x] liftField L d :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨liftedTube h, hOpenU.mem_nhds hx, hInvOn⟩
      exact hEv.fderiv_eq
    have hChain : fderiv ℝ (fun y ↦ liftField L d (R_lin y)) x =
        (fderiv ℝ (liftField L d) (R_lin x)).comp R_lin :=
      ((hdDiff (R_lin x) (by rw [hR_eq]; exact hRotTube θ x hx)).hasFDerivAt.comp x
        R_lin.hasFDerivAt).fderiv
    rw [hChain] at hFderivEq
    rw [gradientWithin, gradientWithin, fderivWithin_of_isOpen hOpenU hx,
      fderivWithin_of_isOpen hOpenU (hRotTube θ x hx)]
    apply ext_inner_right ℝ
    intro w
    obtain ⟨v, rfl⟩ := hSurj w
    rw [← hR_eq, InnerProductSpace.toDual_symm_apply, hIso, InnerProductSpace.toDual_symm_apply]
    have hApp := congrArg (fun L_clm : Cartesian →L[ℝ] ℝ ↦ L_clm v) hFderivEq
    simpa [ContinuousLinearMap.comp_apply] using hApp
  have hReflOpen : EqOn (fun x : Cartesian ↦ gCont (WithLp.toLp 2 ![x 0, -x 1, x 2]))
      (fun x ↦ WithLp.toLp 2 ![(gCont x) 0, -(gCont x) 1, (gCont x) 2]) (liftedTube h) := by
    intro x hx
    dsimp only
    rw [hgEqOpen (hReflTube x hx), hgEqOpen hx]
    let S_lin : Cartesian →L[ℝ] Cartesian :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i ↦ match i with
          | 0 => EuclideanSpace.proj 0
          | 1 => -EuclideanSpace.proj 1
          | 2 => EuclideanSpace.proj 2)
    have hS_eq : (S_lin : Cartesian → Cartesian) = fun y ↦ WithLp.toLp 2 ![y 0, -y 1, y 2] := by
      ext y i; fin_cases i <;> simp [S_lin]
    have hIso : ∀ u v : Cartesian, ⟪S_lin u, S_lin v⟫_ℝ = ⟪u, v⟫_ℝ := by
      intro u v
      have hS0 (z : Cartesian) : S_lin z 0 = z 0 := by rw [hS_eq]; rfl
      have hS1 (z : Cartesian) : S_lin z 1 = -z 1 := by rw [hS_eq]; rfl
      have hS2 (z : Cartesian) : S_lin z 2 = z 2 := by rw [hS_eq]; rfl
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_three]
      rw [hS0 u, hS1 u, hS2 u, hS0 v, hS1 v, hS2 v]
      ring
    have hSurj : ∀ w : Cartesian, ∃ v : Cartesian, S_lin v = w := by
      intro w
      refine ⟨WithLp.toLp 2 ![w 0, -w 1, w 2], ?_⟩
      rw [hS_eq]
      ext i; fin_cases i <;> simp
    have hInvOn : ∀ y ∈ liftedTube h, liftField L d (S_lin y) = liftField L d y := by
      intro y hy
      rw [hS_eq]
      have hPrj : periodicProjection L (WithLp.toLp 2 ![y 0, -y 1, y 2]) =
          (WithLp.toLp 2 ![(periodicProjection L y).1 0, -(periodicProjection L y).1 1],
            (periodicProjection L y).2) := by
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl
      change d (periodicProjection L (WithLp.toLp 2 ![y 0, -y 1, y 2])) = d (periodicProjection L y)
      rw [hPrj]
      exact (hdInv (periodicProjection L y) (subset_closure hy)).2
    have hFderivEq : fderiv ℝ (fun y ↦ liftField L d (S_lin y)) x = fderiv ℝ (liftField L d) x := by
      have hEv : (fun y ↦ liftField L d (S_lin y)) =ᶠ[𝓝 x] liftField L d :=
        Filter.eventuallyEq_iff_exists_mem.mpr ⟨liftedTube h, hOpenU.mem_nhds hx, hInvOn⟩
      exact hEv.fderiv_eq
    have hChain : fderiv ℝ (fun y ↦ liftField L d (S_lin y)) x =
        (fderiv ℝ (liftField L d) (S_lin x)).comp S_lin :=
      ((hdDiff (S_lin x) (by rw [hS_eq]; exact hReflTube x hx)).hasFDerivAt.comp x
        S_lin.hasFDerivAt).fderiv
    rw [hChain] at hFderivEq
    rw [gradientWithin, gradientWithin, fderivWithin_of_isOpen hOpenU hx,
      fderivWithin_of_isOpen hOpenU (hReflTube x hx)]
    apply ext_inner_right ℝ
    intro w
    obtain ⟨v, rfl⟩ := hSurj w
    have hSx : WithLp.toLp 2 ![x 0, -x 1, x 2] = S_lin x := (congrFun hS_eq x).symm
    have hSg : WithLp.toLp 2 ![((InnerProductSpace.toDual ℝ Cartesian).symm
        (fderiv ℝ (liftField L d) x)) 0,
      -((InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ (liftField L d) x)) 1,
      ((InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ (liftField L d) x)) 2] =
      S_lin ((InnerProductSpace.toDual ℝ Cartesian).symm (fderiv ℝ (liftField L d) x)) :=
      (congrFun hS_eq _).symm
    rw [hSx, hSg, hIso, InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply]
    have hApp := congrArg (fun L_clm : Cartesian →L[ℝ] ℝ ↦ L_clm v) hFderivEq
    simpa [ContinuousLinearMap.comp_apply] using hApp
  have hRotClosed : ∀ θ : ℝ, EqOn (fun x : Cartesian ↦ gCont (rotateCartesian θ x))
      (fun x ↦ rotateCartesian θ (gCont x)) (liftedClosedTube h) := by
    intro θ
    exact (hRotOpen θ).of_subset_closure
      (hgCont.comp (continuous_rotateCartesian θ).continuousOn
        (fun y hy ↦ liftedClosedTube_rotateCartesian hc hp θ hy))
      ((continuous_rotateCartesian θ).comp_continuousOn hgCont)
      subset_liftedClosedTube hCl.ge
  have hReflClosed : EqOn (fun x : Cartesian ↦ gCont (WithLp.toLp 2 ![x 0, -x 1, x 2]))
      (fun x ↦ WithLp.toLp 2 ![(gCont x) 0, -(gCont x) 1, (gCont x) 2]) (liftedClosedTube h) := by
    exact hReflOpen.of_subset_closure
      (hgCont.comp continuous_reflectCartesian.continuousOn
        (fun y hy ↦ liftedClosedTube_reflectCartesian hc hp hy))
      (continuous_reflectCartesian.comp_continuousOn hgCont)
      subset_liftedClosedTube hCl.ge
  have hEquiv : VelocityO2EquivariantOn (closure (tube h)) gradD := by
    intro p hpCl
    let x : Cartesian := cellRep L p
    have hPrj : periodicProjection L x = p := periodicProjection_cellRep p
    have hxCl : x ∈ liftedClosedTube h := by
      change periodicProjection L x ∈ closure (tube h)
      rwa [hPrj]
    refine ⟨fun θ ↦ ?_, ?_⟩
    · have hEqP : (rotateTransverse θ p.1, p.2) = periodicProjection L (rotateCartesian θ x) := by
        rw [← hPrj]
        apply Prod.ext
        · ext i; fin_cases i <;> simp [periodicProjection, rotateCartesian, rotateTransverse]
        · rfl
      rw [hEqP]
      change gradD (periodicProjection L (rotateCartesian θ x)) = rotateCartesian θ (gradD p)
      rw [← hPrj]
      change liftField L gradD (rotateCartesian θ x) = rotateCartesian θ (liftField L gradD x)
      rw [hLiftEq (liftedClosedTube_rotateCartesian hc hp θ hxCl), hLiftEq hxCl]
      exact hRotClosed θ hxCl
    · have hEqP : (WithLp.toLp 2 ![p.1 0, -p.1 1], p.2) =
          periodicProjection L (WithLp.toLp 2 ![x 0, -x 1, x 2]) := by
        rw [← hPrj]
        apply Prod.ext
        · ext i; fin_cases i <;> rfl
        · rfl
      rw [hEqP]
      change gradD (periodicProjection L (WithLp.toLp 2 ![x 0, -x 1, x 2])) =
        WithLp.toLp 2 ![(gradD p) 0, -(gradD p) 1, (gradD p) 2]
      rw [← hPrj]
      change liftField L gradD (WithLp.toLp 2 ![x 0, -x 1, x 2]) =
        WithLp.toLp 2 ![(liftField L gradD x) 0, -(liftField L gradD x) 1, (liftField L gradD x) 2]
      rw [hLiftEq (liftedClosedTube_reflectCartesian hc hp hxCl), hLiftEq hxCl]
      exact hReflClosed hxCl
  exact ⟨gradD, hLiftOpen, hGradCont, hHasGrad, hNormLe, hEquiv⟩

/-- The `periodicWallMeasure h` is a finite measure when `h` is positive and `C¹`. -/
theorem isFiniteMeasure_periodicWallMeasure {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z) :
    IsFiniteMeasure (periodicWallMeasure h) := by
  obtain ⟨C, _hC, hLe⟩ := exists_periodicWallMeasure_le_radialBase hh hp
  have : IsFiniteMeasure (radialBaseMeasure h) := isFiniteMeasure_radialBase hh.continuous
  refine ⟨lt_of_le_of_lt (hLe univ) ?_⟩
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)

/-- A periodic field with `HasClosedTubeHolder` defines an `L²(tube h)` function whose norm is
bounded by a constant times `closedTubeHolderNorm`. -/
theorem exists_bulkLp_of_hasClosedTubeHolder {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hp : ∀ z, 0 < h z) {k : ℕ} {ν : ℝ} {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]
    [SecondCountableTopology G]
    {F : PeriodicSpace L → G} (hF : HasClosedTubeHolder L h k ν F) :
    ∃ F_lp : Lp G 2 (volume.restrict (tube h)),
      (⇑F_lp =ᵐ[volume.restrict (tube h)] F) ∧
      ‖F_lp‖ ≤ ((volume.restrict (tube h)).real univ) ^ (1 / 2 : ℝ) *
        closedTubeHolderNorm L h k ν F := by
  have : IsFiniteMeasure (volume.restrict (tube h)) := isFiniteMeasure_restrict_periodicTube hc
  let F_cut : Cartesian → G := fun x ↦ if x ∈ liftedClosedTube h then liftField L F x else 0
  have hContCut : ContinuousOn (liftField L F) (liftedClosedTube h) :=
    continuousOn_liftedClosedTube_of_hasClosedTubeHolder hc hp hF
  have hMeasCut : Measurable F_cut :=
    ContinuousOn.measurable_piecewise hContCut continuousOn_const
      (isClosed_closure.preimage (continuous_periodicProjection L)).measurableSet
  have hBoundCut : ∀ x ∈ fundamentalTube h, ‖F_cut x‖ ≤ closedTubeHolderNorm L h k ν F := by
    intro x hx
    change ‖if x ∈ liftedClosedTube h then liftField L F x else 0‖ ≤ closedTubeHolderNorm L h k ν F
    have hSub : x ∈ liftedClosedTube h := subset_liftedClosedTube hx.1
    split_ifs
    exact norm_liftField_le_closedTubeHolderNorm hc hp hF hSub
  have hIsFinFund : IsFiniteMeasure (volume.restrict (fundamentalTube h)) := by
    have hPres := measurePreserving_periodicProjection_tube hc
    have hFin := this.measure_univ_lt_top
    rw [← hPres.map_eq, Measure.map_apply hPres.measurable MeasurableSet.univ, Set.preimage_univ] at hFin
    exact ⟨hFin⟩
  have hMemFund : MemLp F_cut 2 (volume.restrict (fundamentalTube h)) :=
    MemLp.of_bound hMeasCut.aestronglyMeasurable (closedTubeHolderNorm L h k ν F)
      (ae_restrict_of_forall_mem (measurableSet_fundamentalTube hc) hBoundCut)
  obtain ⟨hMemPer, _hNormEq⟩ := memLp_periodize_tube hc hMeasCut hMemFund
  have hPerEq : ∀ q : PeriodicSpace L, periodize (L := L) F_cut q =
      if q ∈ closure (tube h) then F q else 0 := by
    intro q
    have hDef : periodize (L := L) F_cut q =
        if cellRep L q ∈ liftedClosedTube h then liftField L F (cellRep L q) else 0 := rfl
    rw [hDef]
    have hPrj : periodicProjection L (cellRep L q) = q := periodicProjection_cellRep q
    have hMem : cellRep L q ∈ liftedClosedTube h ↔ q ∈ closure (tube h) := by
      change periodicProjection L _ ∈ closure (tube h) ↔ _
      rw [hPrj]
    split_ifs with h1 h2 h2
    · change F (periodicProjection L _) = F q; rw [hPrj]
    · exact absurd (hMem.mp h1) h2
    · exact absurd (hMem.mpr h2) h1
    · rfl
  have hMemF : MemLp F 2 (volume.restrict (tube h)) := by
    refine hMemPer.ae_eq (ae_restrict_of_forall_mem (isOpen_tube hc).measurableSet fun q hq ↦ ?_)
    rw [hPerEq q]
    split_ifs with h2
    · rfl
    · exact absurd (subset_closure hq) h2
  refine ⟨hMemF.toLp F, hMemF.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  have hLe := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := volume.restrict (tube h))
    (f := F) (C := closedTubeHolderNorm L h k ν F)
    (ae_restrict_of_forall_mem (isOpen_tube hc).measurableSet fun q hq ↦ ?_)
  · have hLe' : (eLpNorm F 2 (volume.restrict (tube h))).toReal ≤
        ((volume.restrict (tube h)) univ ^ (1 / (2 : ℝ≥0∞).toReal) *
          ENNReal.ofReal (closedTubeHolderNorm L h k ν F)).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top
        (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
        ENNReal.ofReal_ne_top) (by simpa [one_div] using hLe)
    refine hLe'.trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (closedTubeHolderNorm_nonneg F),
      ← ENNReal.toReal_rpow]
    norm_num [Measure.real_def]
  · let x : Cartesian := cellRep L q
    have hPrj : periodicProjection L x = q := periodicProjection_cellRep q
    have hxCl : x ∈ liftedClosedTube h := by
      change periodicProjection L x ∈ closure (tube h)
      rw [hPrj]; exact subset_closure hq
    simpa [liftField, hPrj] using norm_liftField_le_closedTubeHolderNorm hc hp hF hxCl

/-- A wall traction field with `HasWallHolder` defines an `L²(periodicWallMeasure h)` element
whose norm is bounded by a constant times `wallHolderNorm`. -/
theorem exists_wallLp_of_hasWallHolder {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hh : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z) {k : ℕ} {ν : ℝ}
    {b : PeriodicSpace L → Cartesian} (hb : HasWallHolder L h k ν b) :
    ∃ b_lp : PeriodicWallLp h,
      (⇑b_lp =ᵐ[periodicWallMeasure h] fun p ↦ b (periodicWallPoint h p)) ∧
      ‖b_lp‖ ≤ ((periodicWallMeasure h).real univ) ^ (1 / 2 : ℝ) *
        wallHolderNorm L h k ν b := by
  have : IsFiniteMeasure (periodicWallMeasure h) := isFiniteMeasure_periodicWallMeasure hh hp
  let b_wall : ℝ × ℝ → Cartesian := fun p ↦ b (periodicWallPoint h p)
  have hCont : Continuous b_wall := by
    change Continuous (fun p ↦ wallPullback L h b p)
    obtain ⟨J, M, H, hB⟩ := hb
    exact continuousOn_univ.mp (by
      simpa only [closure_univ] using
        ((continuous_eval_const (Fin.elim0 : Fin 0 → ℝ × ℝ)).comp_continuousOn
          (J.continuous 0 (Nat.zero_le k))).congr (fun p _ ↦ (J.value_eq (mem_univ p)).symm))
  have hBound : ∀ p : ℝ × ℝ, ‖b_wall p‖ ≤ wallHolderNorm L h k ν b := fun p ↦
    norm_wallPullback_le_wallHolderNorm hb p
  have hMem : MemLp b_wall 2 (periodicWallMeasure h) :=
    MemLp.of_bound hCont.aestronglyMeasurable (wallHolderNorm L h k ν b)
      (Filter.Eventually.of_forall hBound)
  refine ⟨hMem.toLp b_wall, hMem.coeFn_toLp, ?_⟩
  rw [Lp.norm_toLp]
  have hLe := eLpNorm_le_of_ae_bound (p := (2 : ℝ≥0∞)) (μ := periodicWallMeasure h)
    (f := b_wall) (C := wallHolderNorm L h k ν b) (Filter.Eventually.of_forall hBound)
  have hLe' : (eLpNorm b_wall 2 (periodicWallMeasure h)).toReal ≤
      ((periodicWallMeasure h) univ ^ (1 / (2 : ℝ≥0∞).toReal) *
        ENNReal.ofReal (wallHolderNorm L h k ν b)).toReal :=
    ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top _ _))
      ENNReal.ofReal_ne_top) (by simpa [one_div] using hLe)
  refine hLe'.trans_eq ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (wallHolderNorm_nonneg b),
    ← ENNReal.toReal_rpow]
  norm_num [Measure.real_def]

/-- Relates `AppA.Lemma05Statement.l2Norm (fundamentalTube h) (liftField L u)` to the `Lp` norm
on `tube h`. -/
theorem l2Norm_fundamentalTube_eq_lp {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {G : Type*} [NormedAddCommGroup G]
    (u_lp : Lp G 2 (volume.restrict (tube h))) :
    l2Norm (fundamentalTube h) (liftField L u_lp) = ‖u_lp‖ := by
  have hPres := measurePreserving_periodicProjection_tube hc
  rw [l2Norm, Lp.norm_def]
  congr 1
  exact eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable u_lp) hPres

/-- Global `C¹` maps satisfy `WeakDerivative` on every open set `Ω ⊆ Cartesian`. -/
theorem weakDerivative_of_contDiff {Ω : Set Cartesian} (_hΩ : IsOpen Ω)
    {u : Cartesian → Cartesian} (hu : ContDiff ℝ 1 u) :
    AppA.Lemma03LocalMollify.WeakDerivative volume Ω u (fderiv ℝ u) := by
  intro e ψ hψ hK hSupp
  have hDiff : Differentiable ℝ u := hu.differentiable one_ne_zero
  have hDiffΨ : Differentiable ℝ ψ := (hψ.of_le (by norm_num)).differentiable one_ne_zero
  have hC1Ψ : ContDiff ℝ 1 ψ := hψ.of_le (by norm_num)
  obtain ⟨R, hR⟩ := hK.isCompact.isBounded.subset_ball (0 : Cartesian)
  have hCoord (j : Fin 3) :
      ∫ y in Ω, fderiv ℝ ψ y e * u y j = -∫ y in Ω, ψ y * (fderiv ℝ u y e) j := by
    let g : Cartesian → ℝ := fun y ↦ ψ y * u y j
    let W : Cartesian → Cartesian := fun y ↦ g y • e
    have hW1 : ContDiff ℝ 1 W :=
      (hC1Ψ.mul (((EuclideanSpace.proj j).contDiff (n := (1 : ℕ))).comp hu)).smul contDiff_const
    have hWSupp : ∀ y ∉ Metric.ball (0 : Cartesian) R, W y = 0 := by
      intro y hy
      have hyT : y ∉ tsupport ψ := fun hIn ↦ hy (hR hIn)
      have hψ0 : ψ y = 0 := image_eq_zero_of_notMem_tsupport hyT
      simp [W, g, hψ0]
    have hDivZero := integral_divergenceOf_eq_zero_of_compactSupport hW1 hWSupp
    have hDivW (y : Cartesian) : divergenceOf (fderiv ℝ W y) = fderiv ℝ g y e := by
      have hgD : DifferentiableAt ℝ g y := by
        have hpj : DifferentiableAt ℝ (fun v : Cartesian ↦ (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) v)
            (u y) := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).differentiableAt
        exact (hDiffΨ y).mul (hpj.comp y (hDiff y))
      have hFDW : fderiv ℝ W y = (fderiv ℝ g y).smulRight e :=
        (hgD.hasFDerivAt.smul_const e).fderiv
      rw [divergenceOf, hFDW]
      simp only [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, smul_eq_mul]
      rw [fderiv_apply_sum_eq_sum_mul e (fderiv ℝ g y)]
      congr 1
      simpa [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e
    have hZeroG : (∫ y : Cartesian, fderiv ℝ g y e) = 0 := by
      simpa only [hDivW] using hDivZero
    have hZeroOn : (∫ y in Ω, fderiv ℝ g y e) = 0 := by
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero ?_, hZeroG]
      intro y hy
      have hyT : y ∉ tsupport ψ := fun hIn ↦ hy (hSupp hIn)
      have hEv : g =ᶠ[𝓝 y] 0 := by
        filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hyT] with z hz
        simp [g, image_eq_zero_of_notMem_tsupport hz]
      simp [hEv.fderiv_eq]
    have hDerivG (y : Cartesian) :
        fderiv ℝ g y e = fderiv ℝ ψ y e * u y j + ψ y * (fderiv ℝ u y e) j := by
      have hFD : fderiv ℝ g y = u y j • fderiv ℝ ψ y + ψ y • ((EuclideanSpace.proj j).comp (fderiv ℝ u y)) := by
        have h1 : HasFDerivAt ψ (fderiv ℝ ψ y) y := (hDiffΨ y).hasFDerivAt
        have h2 : HasFDerivAt (fun z ↦ (u z) j)
            ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).comp (fderiv ℝ u y)) y :=
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt.comp y (hDiff y).hasFDerivAt
        have hMul : fderiv ℝ (fun z ↦ ψ z * (u z) j) y =
            ψ y • ((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).comp (fderiv ℝ u y)) +
              (u y j) • fderiv ℝ ψ y :=
          (h1.mul h2).fderiv
        change fderiv ℝ (fun z ↦ ψ z * (u z) j) y = _
        rw [hMul, add_comm]
      rw [hFD]
      simp [mul_comm]
    have hInt1 : IntegrableOn (fun y ↦ fderiv ℝ ψ y e * u y j) Ω volume := by
      have hCont : Continuous (fun y ↦ fderiv ℝ ψ y e * u y j) :=
        (((hC1Ψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).mul
          ((PiLp.continuous_apply 2 _ j).comp hu.continuous))
      have hS : HasCompactSupport (fun y ↦ fderiv ℝ ψ y e * u y j) :=
        HasCompactSupport.of_support_subset_isCompact hK.isCompact fun y hy ↦ by
          by_contra hNot
          have hEv : ψ =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          exact hy (by simp [hEv.fderiv_eq])
      exact (hCont.integrable_of_hasCompactSupport hS).integrableOn
    have hInt2 : IntegrableOn (fun y ↦ ψ y * (fderiv ℝ u y e) j) Ω volume := by
      have hCont : Continuous (fun y ↦ ψ y * (fderiv ℝ u y e) j) :=
        hψ.continuous.mul ((PiLp.continuous_apply 2 _ j).comp
          ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const))
      have hS : HasCompactSupport (fun y ↦ ψ y * (fderiv ℝ u y e) j) :=
        HasCompactSupport.of_support_subset_isCompact hK.isCompact fun y hy ↦ by
          by_contra hNot
          exact hy (by simp [image_eq_zero_of_notMem_tsupport hNot])
      exact (hCont.integrable_of_hasCompactSupport hS).integrableOn
    have hSum : (∫ y in Ω, fderiv ℝ ψ y e * u y j) + (∫ y in Ω, ψ y * (fderiv ℝ u y e) j) = 0 := by
      rw [← integral_add hInt1 hInt2]
      simpa only [hDerivG] using hZeroOn
    linarith
  ext j
  rw [PiLp.neg_apply]
  have hL : (∫ y in Ω, fderiv ℝ ψ y e • u y) j = ∫ y in Ω, (fderiv ℝ ψ y e • u y) j := by
    have hIntL : IntegrableOn (fun y ↦ fderiv ℝ ψ y e • u y) Ω volume := by
      have hCont : Continuous (fun y ↦ fderiv ℝ ψ y e • u y) :=
        ((hC1Ψ.continuous_fderiv one_ne_zero).clm_apply continuous_const).smul hu.continuous
      have hS : HasCompactSupport (fun y ↦ fderiv ℝ ψ y e • u y) :=
        HasCompactSupport.of_support_subset_isCompact hK.isCompact fun y hy ↦ by
          by_contra hNot
          have hEv : ψ =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hNot] with z hz
            exact image_eq_zero_of_notMem_tsupport hz
          exact hy (by simp [hEv.fderiv_eq])
      exact (hCont.integrable_of_hasCompactSupport hS).integrableOn
    exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) hIntL).symm
  have hR' : (∫ y in Ω, ψ y • fderiv ℝ u y e) j = ∫ y in Ω, (ψ y • fderiv ℝ u y e) j := by
    have hIntR : IntegrableOn (fun y ↦ ψ y • fderiv ℝ u y e) Ω volume := by
      have hCont : Continuous (fun y ↦ ψ y • fderiv ℝ u y e) :=
        hψ.continuous.smul ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)
      have hS : HasCompactSupport (fun y ↦ ψ y • fderiv ℝ u y e) :=
        HasCompactSupport.of_support_subset_isCompact hK.isCompact fun y hy ↦ by
          by_contra hNot
          exact hy (by simp [image_eq_zero_of_notMem_tsupport hNot])
      exact (hCont.integrable_of_hasCompactSupport hS).integrableOn
    exact (ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j) hIntR).symm
  rw [hL, hR']
  exact hCoord j
  where
    fderiv_apply_sum_eq_sum_mul (e : Cartesian) (L : Cartesian →L[ℝ] ℝ) :
        ∑ i : Fin 3, L (EuclideanSpace.single i (1 : ℝ)) * e i =
          L (∑ i : Fin 3, e i • EuclideanSpace.single i (1 : ℝ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]

/-- Pulls back an almost-everywhere predicate on `tube h` to `liftedTube h`. -/
theorem ae_restrict_liftedTube_of_ae_tube {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {P : PeriodicSpace L → Prop}
    (hP : ∀ᵐ q ∂volume.restrict (tube h), P q) :
    ∀ᵐ x ∂volume.restrict (liftedTube h), P (periodicProjection L x) := by
  have hL : (0 : ℝ) < L := Fact.out
  have hFund : ∀ᵐ x ∂volume.restrict (fundamentalTube h), P (periodicProjection L x) :=
    (measurePreserving_periodicProjection_tube hc).quasiMeasurePreserving.tendsto_ae.eventually hP
  let T : ℤ → Cartesian → Cartesian := fun k x ↦ x + WithLp.toLp 2 ![0, 0, (-k : ℝ) * L]
  let S : ℤ → Set Cartesian := fun k ↦ T k ⁻¹' fundamentalTube h
  have hCov : liftedTube h ⊆ ⋃ k : ℤ, S k := by
    intro x hx
    rw [mem_iUnion]
    let k : ℤ := ⌊x 2 / L⌋
    refine ⟨k, ?_, ?_⟩
    · simpa [T, zsmul_eq_mul] using (mem_liftedTube_zsmul (-k) x).mpr hx
    · have h1 : (k : ℝ) * L ≤ x 2 := (le_div_iff₀ hL).mp (Int.floor_le (x 2 / L))
      have h2 : x 2 < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL).mp (Int.lt_floor_add_one (x 2 / L))
      have hx2 : (T k x) 2 = x 2 - (k : ℝ) * L := by simp [T]; ring
      show (T k x) 2 ∈ Ico 0 L
      rw [hx2]; exact ⟨by linarith, by linarith⟩
  have hShiftAE : ∀ k : ℤ, ∀ᵐ x ∂volume.restrict (S k), P (periodicProjection L x) := by
    intro k
    have hPresK : MeasurePreserving (T k) (volume.restrict (S k))
        (volume.restrict (fundamentalTube h)) :=
      (measurePreserving_add_right volume (WithLp.toLp 2 ![0, 0, (-k : ℝ) * L])).restrict_preimage
        (measurableSet_fundamentalTube hc)
    filter_upwards [hPresK.quasiMeasurePreserving.tendsto_ae.eventually hFund] with x hx
    have hPrj : periodicProjection L (T k x) = periodicProjection L x := by
      apply Prod.ext
      · ext i; fin_cases i <;> simp [T, periodicProjection]
      · exact QuotientAddGroup.eq.mpr (AddSubgroup.mem_zmultiples_iff.mpr
          ⟨k, by simp [T, zsmul_eq_mul]⟩)
    rwa [hPrj] at hx
  have hUnionAE : ∀ᵐ x ∂volume.restrict (⋃ k : ℤ, S k), P (periodicProjection L x) := by
    rw [ae_iff, Measure.restrict_apply₀']
    · have hSubNull : (⋃ k : ℤ, S k) ∩ {x | ¬ P (periodicProjection L x)} =
          ⋃ k : ℤ, (S k ∩ {x | ¬ P (periodicProjection L x)}) := iUnion_inter _ _
      rw [inter_comm, hSubNull]
      refine measure_iUnion_null fun k ↦ ?_
      have hk := hShiftAE k
      rw [ae_iff, Measure.restrict_apply₀'] at hk
      · rwa [inter_comm] at hk
      · exact (measurableSet_fundamentalTube hc).preimage (continuous_id.add continuous_const).measurable
          |>.nullMeasurableSet
    · exact (MeasurableSet.iUnion fun k ↦
        (measurableSet_fundamentalTube hc).preimage
          (continuous_id.add continuous_const).measurable).nullMeasurableSet
  exact ae_restrict_of_ae_restrict_of_subset hCov hUnionAE

/-- A smooth periodic test field `ψ : PeriodicSpace L → Cartesian` defines an element of
`periodicH1Graph hc` with `.fst =ᵐ ψ` and `gradientOperator ∘ .snd =ᵐ fderiv ℝ (liftField L ψ)`. -/
theorem smoothPeriodic_mem_periodicH1Graph {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) {ψ : PeriodicSpace L → Cartesian}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) (liftField L ψ)) :
    ∃ v : periodicH1Graph hc,
      (⇑(v : PeriodicSobolevJet h).fst =ᵐ[volume.restrict (tube h)] ψ) ∧
      (∀ᵐ x ∂volume.restrict (fundamentalTube h),
        gradientOperator (liftField L (v : PeriodicSobolevJet h).snd x) =
          fderiv ℝ (liftField L ψ) x) := by
  have hL : (0 : ℝ) < L := Fact.out
  have : IsFiniteMeasure (volume.restrict (tube h)) := isFiniteMeasure_restrict_periodicTube hc
  have hC1 : ContDiff ℝ 1 (liftField L ψ) := hψ.of_le (by simp)
  let Dψ_per : PeriodicSpace L → FrobeniusGradient :=
    periodize (L := L) (gradientEntries (liftField L ψ))
  have hLiftD : ∀ x : Cartesian, liftField L Dψ_per x = gradientEntries (liftField L ψ) x := by
    intro x
    let x_cell : Cartesian := cellRep L (periodicProjection L x)
    have hxCell2 : x_cell 2 ∈ Ico 0 L := cellRep_two_mem (periodicProjection L x)
    have hEqMod : ((x_cell 2 : ℝ) : AddCircle L) = (x 2 : AddCircle L) := by
      rw [cellRep_two]; exact AddCircle.coe_equivIco
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp (QuotientAddGroup.eq.mp hEqMod)
    have hxShift : x_cell = x + WithLp.toLp 2 ![0, 0, (-k : ℝ) * L] := by
      ext i; fin_cases i
      · simp [x_cell, cellRep, periodicProjection]
      · simp [x_cell, cellRep, periodicProjection]
      · have hk' : (-k : ℝ) * L = x_cell 2 - x 2 := by
          have := hk; simp [zsmul_eq_mul] at this; linarith
        simp [hk']
    have hPerV : liftField L Dψ_per x = liftField L Dψ_per x_cell := by
      rw [hxShift]; simpa [zsmul_eq_mul] using (liftField_periodic_zsmul Dψ_per (-k) x).symm
    rw [hPerV, liftField_periodize_of_mem _ hxCell2, hxShift]
    ext p
    have hFderivPer :
        fderiv ℝ (fun y ↦ (liftField L ψ y) p.1) (x + WithLp.toLp 2 ![0, 0, (-k : ℝ) * L]) =
          fderiv ℝ (fun y ↦ (liftField L ψ y) p.1) x := by
      change fderiv ℝ (liftField L (fun q ↦ (ψ q) p.1)) (x + WithLp.toLp 2 ![0, 0, (-k : ℝ) * L]) =
        fderiv ℝ (liftField L (fun q ↦ (ψ q) p.1)) x
      simpa only [zsmul_eq_mul, Int.cast_neg, neg_mul] using
        liftField_fderiv_periodic_zsmul (fun q ↦ (ψ q) p.1) (-k) x
    have hCoordEq :
        fderiv ℝ (liftField L ψ) (x + WithLp.toLp 2 ![0, 0, (-k : ℝ) * L])
            (EuclideanSpace.single p.2 1) p.1 =
          fderiv ℝ (liftField L ψ) x (EuclideanSpace.single p.2 1) p.1 := by
      have hDiff1 : DifferentiableAt ℝ (liftField L ψ) (x + WithLp.toLp 2 ![0, 0, (-k : ℝ) * L]) :=
        hC1.differentiable one_ne_zero _
      have hDiff2 : DifferentiableAt ℝ (liftField L ψ) x :=
        hC1.differentiable one_ne_zero _
      have hL1 := ((EuclideanSpace.proj p.1).hasFDerivAt.comp _ hDiff1.hasFDerivAt).fderiv
      have hL2 := ((EuclideanSpace.proj p.1).hasFDerivAt.comp _ hDiff2.hasFDerivAt).fderiv
      have hE := congrArg (fun f ↦ f (EuclideanSpace.single p.2 (1 : ℝ))) (hL1.symm.trans (hFderivPer.trans hL2))
      simpa [EuclideanSpace.proj] using hE
    exact hCoordEq
  have hContΨ : Continuous (liftField L ψ) := hC1.continuous
  have hContD : Continuous (fderiv ℝ (liftField L ψ)) := hC1.continuous_fderiv one_ne_zero
  have hContGradE : Continuous (gradientEntries (liftField L ψ)) := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p ↦ ?_)
    exact (PiLp.continuous_apply 2 _ p.1).comp (hContD.clm_apply continuous_const)
  obtain ⟨zmax, _, hzmax⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hc.continuousOn
  let h_max : ℝ := max (h zmax) 0
  let R : ℝ := h_max + L + 1
  have hFundSub : fundamentalTube h ⊆ Metric.closedBall (0 : Cartesian) R := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right]
    have hxRad : ‖WithLp.toLp 2 ![x 0, x 1]‖ < h (x 2 : AddCircle L) := hx.1
    have hNorm : ‖x‖ ≤ ‖WithLp.toLp 2 ![x 0, x 1]‖ + |x 2| := by
      rw [EuclideanSpace.norm_eq]
      have hSq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≤ (Real.sqrt (x 0 ^ 2 + x 1 ^ 2) + |x 2|) ^ 2 := by
        have hS0 : 0 ≤ Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := Real.sqrt_nonneg _
        have hSq0 : Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ^ 2 = x 0 ^ 2 + x 1 ^ 2 :=
          Real.sq_sqrt (by positivity)
        nlinarith [sq_abs (x 2), abs_nonneg (x 2)]
      have hHorNormEq : ‖WithLp.toLp 2 ![x 0, x 1]‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
        rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
        simp [Real.norm_eq_abs, sq_abs]
      calc Real.sqrt (∑ i : Fin 3, ‖x i‖ ^ 2)
          = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
              simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, add_assoc]
        _ ≤ Real.sqrt ((Real.sqrt (x 0 ^ 2 + x 1 ^ 2) + |x 2|) ^ 2) := Real.sqrt_le_sqrt hSq
        _ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) + |x 2| :=
              Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (abs_nonneg _))
        _ = ‖WithLp.toLp 2 ![x 0, x 1]‖ + |x 2| := by rw [← hHorNormEq]
    have hxZ : |x 2| ≤ L := abs_le.mpr ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩
    have hxH : h (x 2 : AddCircle L) ≤ h_max := (hzmax (mem_univ _)).trans (le_max_left _ _)
    linarith [hxRad]
  obtain ⟨Mψ, hMψ⟩ := (isCompact_closedBall (0 : Cartesian) R).exists_bound_of_continuousOn
    hContΨ.continuousOn
  obtain ⟨MD, hMD⟩ := (isCompact_closedBall (0 : Cartesian) R).exists_bound_of_continuousOn
    hContGradE.continuousOn
  let ψ_cut : Cartesian → Cartesian := fun x ↦ if x ∈ fundamentalTube h then liftField L ψ x else 0
  let D_cut : Cartesian → FrobeniusGradient :=
    fun x ↦ if x ∈ fundamentalTube h then gradientEntries (liftField L ψ) x else 0
  have hMeasΨ : Measurable ψ_cut :=
    hContΨ.measurable.ite (measurableSet_fundamentalTube hc) measurable_const
  have hMeasD : Measurable D_cut :=
    hContGradE.measurable.ite (measurableSet_fundamentalTube hc) measurable_const
  have hIsFinFund : IsFiniteMeasure (volume.restrict (fundamentalTube h)) := by
    have hPres := measurePreserving_periodicProjection_tube hc
    have hFin := this.measure_univ_lt_top
    rw [← hPres.map_eq, Measure.map_apply hPres.measurable MeasurableSet.univ, Set.preimage_univ] at hFin
    exact ⟨hFin⟩
  have hMemΨCut : MemLp ψ_cut 2 (volume.restrict (fundamentalTube h)) :=
    MemLp.of_bound hMeasΨ.aestronglyMeasurable Mψ
      (ae_restrict_of_forall_mem (measurableSet_fundamentalTube hc) fun x hx ↦ by
        change ‖if x ∈ fundamentalTube h then liftField L ψ x else 0‖ ≤ Mψ
        split_ifs
        exact hMψ x (hFundSub hx))
  have hMemDCut : MemLp D_cut 2 (volume.restrict (fundamentalTube h)) :=
    MemLp.of_bound hMeasD.aestronglyMeasurable MD
      (ae_restrict_of_forall_mem (measurableSet_fundamentalTube hc) fun x hx ↦ by
        change ‖if x ∈ fundamentalTube h then gradientEntries (liftField L ψ) x else 0‖ ≤ MD
        split_ifs
        exact hMD x (hFundSub hx))
  obtain ⟨hMemPerΨ, _⟩ := memLp_periodize_tube hc hMeasΨ hMemΨCut
  obtain ⟨hMemPerD, _⟩ := memLp_periodize_tube hc hMeasD hMemDCut
  have hPerΨEq : periodize (L := L) ψ_cut =ᵐ[volume.restrict (tube h)] ψ := by
    filter_upwards [ae_restrict_mem (isOpen_tube hc).measurableSet] with q hq
    let x : Cartesian := cellRep L q
    have hPrj : periodicProjection L x = q := periodicProjection_cellRep q
    have hxFund : x ∈ fundamentalTube h := by
      refine ⟨by change periodicProjection L x ∈ tube h; rwa [hPrj], cellRep_two_mem q⟩
    change (if x ∈ fundamentalTube h then liftField L ψ x else 0) = ψ q
    split_ifs
    change ψ (periodicProjection L x) = ψ q; rw [hPrj]
  have hPerDEq : periodize (L := L) D_cut =ᵐ[volume.restrict (tube h)] Dψ_per := by
    filter_upwards [ae_restrict_mem (isOpen_tube hc).measurableSet] with q hq
    let x : Cartesian := cellRep L q
    have hPrj : periodicProjection L x = q := periodicProjection_cellRep q
    have hxFund : x ∈ fundamentalTube h := by
      refine ⟨by change periodicProjection L x ∈ tube h; rwa [hPrj], cellRep_two_mem q⟩
    have hPerD : periodize (L := L) D_cut q = D_cut x := by
      have hLift : liftField L (periodize D_cut) x = periodize D_cut q :=
        congrArg (periodize D_cut) hPrj
      rw [← hLift]
      exact liftField_periodize_of_mem D_cut (cellRep_two_mem q)
    have hDψ : Dψ_per q = gradientEntries (liftField L ψ) x := by
      have hLift : liftField L Dψ_per x = Dψ_per q := congrArg Dψ_per hPrj
      rw [← hLift]
      exact liftField_periodize_of_mem _ (cellRep_two_mem q)
    rw [hPerD, hDψ]
    dsimp only [D_cut]
    exact ite_eq_left_iff.mpr (fun hNot ↦ absurd hxFund hNot)
  have hMemΨ : MemLp ψ 2 (volume.restrict (tube h)) := hMemPerΨ.ae_eq hPerΨEq
  have hMemD : MemLp Dψ_per 2 (volume.restrict (tube h)) := hMemPerD.ae_eq hPerDEq
  let w : PeriodicSobolevJet h := WithLp.toLp 2 (hMemΨ.toLp ψ, hMemD.toLp Dψ_per)
  have hFstAE : liftField L w.fst =ᵐ[volume.restrict (liftedTube h)] liftField L ψ :=
    ae_restrict_liftedTube_of_ae_tube hc hMemΨ.coeFn_toLp
  have hSndAE : (fun x ↦ gradientOperator (liftField L w.snd x)) =ᵐ[volume.restrict (liftedTube h)]
      fderiv ℝ (liftField L ψ) := by
    filter_upwards [ae_restrict_liftedTube_of_ae_tube hc hMemD.coeFn_toLp] with x hx
    change gradientOperator (liftField L w.snd x) = fderiv ℝ (liftField L ψ) x
    rw [show liftField L w.snd x = liftField L Dψ_per x from hx, hLiftD x,
      gradientOperator_gradientEntries]
  have hWeakW : AppA.Lemma03LocalMollify.WeakDerivative volume (liftedTube h)
      (liftField L w.fst) (fun x ↦ gradientOperator (liftField L w.snd x)) := by
    have hBase := weakDerivative_of_contDiff (isOpen_liftedTube hc) hC1
    intro e φ hφ hK hSupp
    have h1 := hBase e φ hφ hK hSupp
    have hLHS : ∫ y in liftedTube h, fderiv ℝ φ y e • liftField L w.fst y =
        ∫ y in liftedTube h, fderiv ℝ φ y e • liftField L ψ y := by
      refine integral_congr_ae ?_
      filter_upwards [hFstAE] with y hy
      rw [hy]
    have hRHS : ∫ y in liftedTube h, φ y • gradientOperator (liftField L w.snd y) e =
        ∫ y in liftedTube h, φ y • fderiv ℝ (liftField L ψ) y e := by
      refine integral_congr_ae ?_
      filter_upwards [hSndAE] with y hy
      rw [hy]
    rw [hLHS, hRHS]
    exact h1
  refine ⟨⟨w, hWeakW⟩, hMemΨ.coeFn_toLp, ?_⟩
  filter_upwards [ae_restrict_of_ae_restrict_of_subset
    (fun x (hx : x ∈ fundamentalTube h) ↦ hx.1) hSndAE] with x hx
  exact hx

private lemma integrable_inner_of_memLp {X : Type*} [MeasurableSpace X]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} {f g : X → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun x ↦ ⟪f x, g x⟫_ℝ) μ :=
  (MeasureTheory.L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr
    (by filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hfx hgx; rw [hfx, hgx])

private lemma integral_periodicProjection_tube {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) {g : PeriodicSpace L → ℝ}
    (hg : Integrable g (volume.restrict (tube h))) :
    (∫ q in tube h, g q) = ∫ x in fundamentalTube h, g (periodicProjection L x) := by
  have hPres := measurePreserving_periodicProjection_tube hc
  rw [← hPres.map_eq, integral_map hPres.measurable.aemeasurable
    (by rw [hPres.map_eq]; exact hg.aestronglyMeasurable)]

private lemma memLp_cartesianFrobenius_gradientOperator {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) (v : periodicH1Graph hc) :
    MemLp (fun q ↦ cartesianFrobenius (gradientOperator ((v : PeriodicSobolevJet h).snd q)))
      2 (volume.restrict (tube h)) := by
  change MemLp (cartesianFrobenius ∘ fun q ↦ gradientOperator ((v : PeriodicSobolevJet h).snd q))
    2 (volume.restrict (tube h))
  rw [memLp_cartesianFrobenius_iff]
  exact gradientOperator.comp_memLp' (Lp.memLp ((v : PeriodicSobolevJet h).snd))

private lemma memLp_cartesianFrobenius_strain {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) (w : periodicH1Graph hc) :
    MemLp (fun q ↦ cartesianFrobenius (strain (gradientOperator ((w : PeriodicSobolevJet h).snd q))))
      2 (volume.restrict (tube h)) :=
  (Lp.memLp (periodicStrain hc w)).ae_eq (periodicStrain_coeFn hc w)

private lemma frobeniusPairing_const_smul (c : ℝ) (S B : Tensor) :
    frobeniusPairing (c • S) B = c * frobeniusPairing S B := by
  simp only [frobeniusPairing, smul_apply, inner_smul_left, starRingEnd_apply, star_trivial,
    ← Finset.mul_sum]

private lemma frobeniusPairing_sub (S T B : Tensor) :
    frobeniusPairing (S - T) B = frobeniusPairing S B - frobeniusPairing T B := by
  simp only [frobeniusPairing, sub_apply, inner_sub_left, Finset.sum_sub_distrib]

private lemma frobeniusPairing_smul_id (p : ℝ) (B : Tensor) :
    frobeniusPairing (p • ContinuousLinearMap.id ℝ Cartesian) B = p * divergenceOf B := by
  have hS : stress 1 (-p) 0 = p • ContinuousLinearMap.id ℝ Cartesian := by
    ext v i; simp [stress, strain]
  have hZ : frobeniusPairing (strain 0) B = 0 := by
    simp [frobeniusPairing, strain]
  have hP := AppC.Lemma02Stress.stress_pairing (-p) 0 B
  rw [hS, hZ] at hP
  linarith

private lemma frobeniusInner_eq_pairing (A B : Tensor) :
    ⟪cartesianFrobenius A, cartesianFrobenius B⟫_ℝ = frobeniusPairing A B := by
  simp only [PiLp.inner_apply, Fintype.sum_prod_type, cartesianFrobenius_apply, frobeniusPairing]
  exact Finset.sum_comm

private lemma integrableOn_frobeniusPairing_fund {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} {S B : Cartesian → Tensor}
    (hS : MemLp (fun x ↦ cartesianFrobenius (S x)) 2 (volume.restrict (fundamentalTube h)))
    (hB : MemLp (fun x ↦ cartesianFrobenius (B x)) 2 (volume.restrict (fundamentalTube h))) :
    IntegrableOn (fun x ↦ frobeniusPairing (S x) (B x)) (fundamentalTube h) volume := by
  refine (integrable_inner_of_memLp hS hB).congr ?_
  filter_upwards with x
  exact frobeniusInner_eq_pairing (S x) (B x)

private lemma memLp_cartesianFrobenius_fderiv_fund {L : ℝ} [Fact (0 < L)]
    {h : AddCircle L → ℝ} (hc : Continuous h) (ψ : PeriodicSpace L → Cartesian)
    (v : periodicH1Graph hc)
    (hvSnd : ∀ᵐ x ∂volume.restrict (fundamentalTube h),
      gradientOperator (liftField L (v : PeriodicSobolevJet h).snd x) =
        fderiv ℝ (liftField L ψ) x) :
    MemLp (fun x ↦ cartesianFrobenius (fderiv ℝ (liftField L ψ) x)) 2
      (volume.restrict (fundamentalTube h)) := by
  have hPres := measurePreserving_periodicProjection_tube hc
  let D_fn : PeriodicSpace L → Tensor := fun q ↦
    gradientOperator ((v : PeriodicSobolevJet h).snd q)
  have hM : MemLp (liftField L D_fn) 2 (volume.restrict (fundamentalTube h)) :=
    gradientOperator.comp_memLp' ((Lp.memLp ((v : PeriodicSobolevJet h).snd)).comp_measurePreserving hPres)
  change MemLp (cartesianFrobenius ∘ fderiv ℝ (liftField L ψ)) 2 (volume.restrict (fundamentalTube h))
  rw [memLp_cartesianFrobenius_iff]
  exact hM.ae_eq hvSnd

private lemma periodicWeakTraction_viscous_eq {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (η : ℝ) (w : periodicH1Graph hc)
    (ψ : PeriodicSpace L → Cartesian) (v : periodicH1Graph hc)
    (hvSnd : ∀ᵐ x ∂volume.restrict (fundamentalTube h),
      gradientOperator (liftField L (v : PeriodicSobolevJet h).snd x) =
        fderiv ℝ (liftField L ψ) x) :
    let G_fn : PeriodicSpace L → Tensor := fun q ↦
      gradientOperator ((w : PeriodicSobolevJet h).snd q)
    periodicViscousForm hc η w v =
      ∫ x in fundamentalTube h,
        frobeniusPairing ((2 * η) • strain (liftField L G_fn x)) (fderiv ℝ (liftField L ψ) x) := by
  intro G_fn
  have hPres := measurePreserving_periodicProjection_tube hc
  have hMapV : (∫ q in tube h,
      frobeniusPairing (strain (gradientOperator ((w : PeriodicSobolevJet h).snd q)))
        (gradientOperator ((v : PeriodicSobolevJet h).snd q))) =
      ∫ x in fundamentalTube h,
        frobeniusPairing (strain (liftField L G_fn x))
          (gradientOperator (liftField L (v : PeriodicSobolevJet h).snd x)) := by
    have hIntF : Integrable (fun q ↦
        frobeniusPairing (strain (gradientOperator ((w : PeriodicSobolevJet h).snd q)))
          (gradientOperator ((v : PeriodicSobolevJet h).snd q))) (volume.restrict (tube h)) := by
      have hSG := memLp_cartesianFrobenius_strain hc w
      have hSV := memLp_cartesianFrobenius_gradientOperator hc v
      refine (integrable_inner_of_memLp hSG hSV).congr ?_
      filter_upwards with q
      exact frobeniusInner_eq_pairing _ _
    exact integral_periodicProjection_tube hc hIntF
  rw [periodicViscousForm_eq_integral hc η w v, hMapV, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hvSnd] with x hx
  change 2 * η * frobeniusPairing (strain (liftField L G_fn x))
      (gradientOperator (liftField L (v : PeriodicSobolevJet h).snd x)) =
    frobeniusPairing ((2 * η) • strain (liftField L G_fn x)) (fderiv ℝ (liftField L ψ) x)
  rw [hx, frobeniusPairing_const_smul]

private lemma periodicWeakTraction_pressure_eq {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (p_lp : PeriodicSourceLp h)
    (ψ : PeriodicSpace L → Cartesian) (v : periodicH1Graph hc)
    (hvSnd : ∀ᵐ x ∂volume.restrict (fundamentalTube h),
      gradientOperator (liftField L (v : PeriodicSobolevJet h).snd x) =
        fderiv ℝ (liftField L ψ) x) :
    let p_fn : PeriodicSpace L → ℝ := p_lp
    (∫ x in tube h, p_lp x * divergenceOf (gradientOperator ((v : PeriodicSobolevJet h).snd x))) =
      ∫ x in fundamentalTube h,
        frobeniusPairing (liftField L p_fn x • ContinuousLinearMap.id ℝ Cartesian)
          (fderiv ℝ (liftField L ψ) x) := by
  intro p_fn
  have hMapP : (∫ q in tube h, p_lp q *
        divergenceOf (gradientOperator ((v : PeriodicSobolevJet h).snd q))) =
      ∫ x in fundamentalTube h, liftField L p_fn x *
        divergenceOf (gradientOperator (liftField L (v : PeriodicSobolevJet h).snd x)) := by
    have hIntP : Integrable (fun q ↦ p_lp q *
        divergenceOf (gradientOperator ((v : PeriodicSobolevJet h).snd q)))
        (volume.restrict (tube h)) := by
      have hP : MemLp p_lp 2 (volume.restrict (tube h)) := Lp.memLp _
      have hD : MemLp (fun q ↦ divergenceOf (gradientOperator ((v : PeriodicSobolevJet h).snd q))) 2
          (volume.restrict (tube h)) := by
        refine (Lp.memLp (periodicDivergence h v)).ae_eq ?_
        filter_upwards [(ContinuousLinearMap.coeFn_compLpL gradientTrace (p := 2)
          ((v : PeriodicSobolevJet h).snd)).symm] with q hq
        rw [divergenceOf_gradientOperator]
        exact hq.symm
      exact hP.integrable_mul hD
    exact integral_periodicProjection_tube hc hIntP
  rw [hMapP]
  refine integral_congr_ae ?_
  filter_upwards [hvSnd] with x hx
  rw [hx, frobeniusPairing_smul_id]

private lemma periodicWeakTraction_rhs_eq {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hh1 : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (T : PeriodicWallTrace hc)
    {F : PeriodicSpace L → Cartesian} {F_lp : PeriodicBulkLp h}
    (hF : ⇑F_lp =ᵐ[volume.restrict (tube h)] F)
    {b : PeriodicSpace L → Cartesian} {b_lp : PeriodicWallLp h}
    (hb : ⇑b_lp =ᵐ[periodicWallMeasure h] fun p ↦ b (periodicWallPoint h p))
    (hbCont : ContinuousOn (fun p : ℝ × ℝ ↦ liftField L b (wallParam (liftCircle L h) p.1 p.2))
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L))
    (ℓ : ℝ) (ψ : PeriodicSpace L → Cartesian) (hψ : ContDiff ℝ 1 (liftField L ψ))
    (v : periodicH1Graph hc) (hvFst : ⇑(v : PeriodicSobolevJet h).fst =ᵐ[volume.restrict (tube h)] ψ) :
    (∫ x in tube h, ⟪F_lp x, (v : PeriodicSobolevJet h).fst x⟫_ℝ) +
        (∫ q, ⟪b_lp q, T.trace v q⟫_ℝ ∂periodicWallMeasure h) +
        ℓ * (∫ x in tube h, (v : PeriodicSobolevJet h).fst x 2) =
      (∫ x in fundamentalTube h,
          ⟪liftField L (fun q ↦ F q + ℓ • EuclideanSpace.single 2 1) x, liftField L ψ x⟫_ℝ) +
        tubeWallPairing L h (liftField L b) (liftField L ψ) := by
  have hPres := measurePreserving_periodicProjection_tube hc
  have hBulk : (∫ x in tube h, ⟪F_lp x, (v : PeriodicSobolevJet h).fst x⟫_ℝ) =
      ∫ x in fundamentalTube h, ⟪liftField L F x, liftField L ψ x⟫_ℝ := by
    have hMapB := integral_periodicProjection_tube hc
      (integrable_inner_of_memLp (Lp.memLp F_lp) (Lp.memLp (v : PeriodicSobolevJet h).fst))
    rw [hMapB]
    refine integral_congr_ae ?_
    filter_upwards [hPres.quasiMeasurePreserving.tendsto_ae.eventually hF,
      hPres.quasiMeasurePreserving.tendsto_ae.eventually hvFst] with x hx1 hx2
    change ⟪F_lp (periodicProjection L x), (v : PeriodicSobolevJet h).fst (periodicProjection L x)⟫_ℝ = _
    rw [hx1, hx2]
    rfl
  have hAxial : ℓ * (∫ x in tube h, (v : PeriodicSobolevJet h).fst x 2) =
      ∫ x in fundamentalTube h, ⟪liftField L (fun _ ↦ ℓ • EuclideanSpace.single 2 1) x,
        liftField L ψ x⟫_ℝ := by
    have : IsFiniteMeasure (volume.restrict (tube h)) := isFiniteMeasure_restrict_periodicTube hc
    have hMapA : (∫ q in tube h, (v : PeriodicSobolevJet h).fst q 2) =
        ∫ x in fundamentalTube h, (v : PeriodicSobolevJet h).fst (periodicProjection L x) 2 :=
      integral_periodicProjection_tube hc
        ((((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) (2 : Fin 3)).comp_memLp'
          (Lp.memLp (v : PeriodicSobolevJet h).fst)).integrable one_le_two).congr
          (Filter.Eventually.of_forall fun _ ↦ rfl))
    rw [hMapA, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hPres.quasiMeasurePreserving.tendsto_ae.eventually hvFst] with x hx
    change ℓ * (v : PeriodicSobolevJet h).fst (periodicProjection L x) 2 =
      ⟪ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ), liftField L ψ x⟫_ℝ
    rw [hx, inner_smul_left]
    simp [liftField, EuclideanSpace.inner_single_left]
  have hWall : (∫ q, ⟪b_lp q, T.trace v q⟫_ℝ ∂periodicWallMeasure h) =
      tubeWallPairing L h (liftField L b) (liftField L ψ) := by
    have hTrace := T.trace_eq_of_contDiff v ψ hψ hvFst
    have hAE_w : (fun q ↦ ⟪b_lp q, T.trace v q⟫_ℝ) =ᵐ[periodicWallMeasure h]
        fun q ↦ ⟪b (periodicWallPoint h q), ψ (periodicWallPoint h q)⟫_ℝ := by
      filter_upwards [hb, hTrace] with q hq1 hq2
      rw [hq1, hq2]; rfl
    have hContLiftΨ : Continuous (liftField L ψ) := hψ.continuous
    rw [integral_congr_ae hAE_w,
      tubeWallPairing_eq_integral_periodicWallMeasure (fun z ↦ (hp z).le) hbCont
        (hContLiftΨ.comp (by
          refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
          fin_cases i
          · exact (hh1.continuous.comp continuous_snd).mul (Real.continuous_cos.comp continuous_fst)
          · exact (hh1.continuous.comp continuous_snd).mul (Real.continuous_sin.comp continuous_fst)
          · exact continuous_snd)).continuousOn
        hh1.continuous (hh1.continuous_deriv le_rfl)]
  have hIntF_fund : IntegrableOn (fun x ↦ ⟪liftField L F x, liftField L ψ x⟫_ℝ)
      (fundamentalTube h) volume := by
    have hF_m : MemLp (liftField L F) 2 (volume.restrict (fundamentalTube h)) :=
      (Lp.memLp F_lp).comp_measurePreserving hPres |>.ae_eq
        (hPres.quasiMeasurePreserving.tendsto_ae.eventually hF)
    have hΨ_m : MemLp (liftField L ψ) 2 (volume.restrict (fundamentalTube h)) :=
      (Lp.memLp ((v : PeriodicSobolevJet h).fst)).comp_measurePreserving hPres |>.ae_eq
        (hPres.quasiMeasurePreserving.tendsto_ae.eventually hvFst)
    exact integrable_inner_of_memLp hF_m hΨ_m
  have hIntA_fund : IntegrableOn (fun x ↦
      ⟪liftField L (fun _ : PeriodicSpace L ↦ ℓ • EuclideanSpace.single (2 : Fin 3) 1) x,
        liftField L ψ x⟫_ℝ) (fundamentalTube h) volume := by
    have : IsFiniteMeasure (volume.restrict (fundamentalTube h)) := ⟨by
      have hFin := (isFiniteMeasure_restrict_periodicTube hc).measure_univ_lt_top
      rwa [← hPres.map_eq, Measure.map_apply hPres.measurable MeasurableSet.univ,
        Set.preimage_univ] at hFin⟩
    have hC_m : MemLp (liftField L (fun _ : PeriodicSpace L ↦
        ℓ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))) 2 (volume.restrict (fundamentalTube h)) :=
      memLp_const _
    have hΨ_m : MemLp (liftField L ψ) 2 (volume.restrict (fundamentalTube h)) :=
      (Lp.memLp ((v : PeriodicSobolevJet h).fst)).comp_measurePreserving hPres |>.ae_eq
        (hPres.quasiMeasurePreserving.tendsto_ae.eventually hvFst)
    exact integrable_inner_of_memLp hC_m hΨ_m
  rw [hBulk, hWall, hAxial]
  have hAdd : (∫ x in fundamentalTube h, ⟪liftField L F x, liftField L ψ x⟫_ℝ) +
      (∫ x in fundamentalTube h, ⟪liftField L (fun _ ↦ ℓ • EuclideanSpace.single 2 1) x,
        liftField L ψ x⟫_ℝ) =
      ∫ x in fundamentalTube h,
        ⟪liftField L (fun q ↦ F q + ℓ • EuclideanSpace.single 2 1) x, liftField L ψ x⟫_ℝ := by
    rw [← integral_add hIntF_fund hIntA_fund]
    refine setIntegral_congr_fun (measurableSet_fundamentalTube hc) fun x _ ↦ ?_
    change ⟪liftField L F x, liftField L ψ x⟫_ℝ +
        ⟪ℓ • EuclideanSpace.single 2 1, liftField L ψ x⟫_ℝ =
      ⟪liftField L F x + ℓ • EuclideanSpace.single 2 1, liftField L ψ x⟫_ℝ
    rw [inner_add_left]
  linarith

/-- Bridges a solution `(w.1, w.2)` of `IsPeriodicWeakTraction` to `AppA.Lemma05Statement.TubeWeakSolution`
with zero tensor correction `Φ = 0` and body force `f_tot = F + ℓ • e₂`. -/
theorem tubeWeakSolution_of_periodicWeakTraction {L : ℝ} [Fact (0 < L)] {h : AddCircle L → ℝ}
    (hc : Continuous h) (hh1 : ContDiff ℝ 1 (liftCircle L h)) (hp : ∀ z, 0 < h z)
    (A : PeriodicAveraging hc) (T : PeriodicWallTrace hc) (η : ℝ)
    {F : PeriodicSpace L → Cartesian} {F_lp : PeriodicBulkLp h}
    (hF : ⇑F_lp =ᵐ[volume.restrict (tube h)] F)
    {b : PeriodicSpace L → Cartesian} {b_lp : PeriodicWallLp h}
    (hb : ⇑b_lp =ᵐ[periodicWallMeasure h] fun p ↦ b (periodicWallPoint h p))
    (hbCont : ContinuousOn (fun p : ℝ × ℝ ↦ liftField L b (wallParam (liftCircle L h) p.1 p.2))
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 L))
    {d : Pressure L} {d_dat : FixedDatum A}
    (hd : ⇑(d_dat.fst : PeriodicSourceLp h) =ᵐ[volume.restrict (tube h)] d)
    {w : fixedVelocity A × FixedDatum A}
    (hw : IsPeriodicWeakTraction A η (periodicTractionLoad T (F_lp, b_lp)) d_dat w) :
    let u_fn : PeriodicSpace L → Cartesian := (w.1 : PeriodicSobolevJet h).fst
    let G_fn : PeriodicSpace L → Tensor := fun q ↦
      gradientOperator ((w.1 : PeriodicSobolevJet h).snd q)
    let p_fn : PeriodicSpace L → ℝ := (w.2.fst : PeriodicSourceLp h)
    let f_tot : PeriodicSpace L → Cartesian := fun q ↦ F q + w.2.snd • EuclideanSpace.single 2 1
    TubeWeakSolution η h u_fn G_fn p_fn f_tot 0 d b := by
  intro u_fn G_fn p_fn f_tot
  have hPres := measurePreserving_periodicProjection_tube hc
  have hMemU : MemLp (liftField L u_fn) 2 (volume.restrict (fundamentalTube h)) :=
    (Lp.memLp ((w.1 : PeriodicSobolevJet h).fst)).comp_measurePreserving hPres
  have hMemG : MemLp (liftField L G_fn) 2 (volume.restrict (fundamentalTube h)) :=
    gradientOperator.comp_memLp'
      ((Lp.memLp ((w.1 : PeriodicSobolevJet h).snd)).comp_measurePreserving hPres)
  have hMemP : MemLp (liftField L p_fn) 2 (volume.restrict (fundamentalTube h)) :=
    (Lp.memLp ((w.2.fst : PeriodicSourceLp h))).comp_measurePreserving hPres
  have hWeakD : AppA.Lemma03LocalMollify.WeakDerivative volume (liftedTube h)
      (liftField L u_fn) (liftField L G_fn) :=
    periodicH1Graph_weakDerivative hc (w.1 : periodicH1Graph hc)
  have hDiv : ∀ᵐ x ∂volume.restrict (liftedTube h),
      divergenceOf (liftField L G_fn x) = liftField L d x := by
    have hDivTube : (fun q ↦ divergenceOf (gradientOperator ((w.1 : PeriodicSobolevJet h).snd q))) =ᵐ[volume.restrict (tube h)] d := by
      have hCon := congrArg (fun x : FixedDatum A ↦ (x.fst : PeriodicSourceLp h)) hw.1
      change periodicDivergence h (w.1 : periodicH1Graph hc) = d_dat.fst at hCon
      have hAE1 := (ContinuousLinearMap.coeFn_compLpL gradientTrace (p := 2)
        ((w.1 : PeriodicSobolevJet h).snd)).symm
      have hAE2 : ⇑(periodicDivergence h (w.1 : periodicH1Graph hc)) =ᵐ[volume.restrict (tube h)] d := by
        rwa [hCon]
      filter_upwards [hAE1, hAE2] with q hq1 hq2
      rw [divergenceOf_gradientOperator]
      have hTrEq : gradientTrace ((w.1 : PeriodicSobolevJet h).snd q) = d q := by
        rw [hq1, ← hq2]; rfl
      simpa only [gradientTrace_apply] using hTrEq
    exact ae_restrict_liftedTube_of_ae_tube hc hDivTube
  refine ⟨hMemU, hMemG, hMemP, hWeakD, hDiv, ?_⟩
  intro ψ hψ
  obtain ⟨v, hvFst, hvSnd⟩ := smoothPeriodic_mem_periodicH1Graph hc hψ
  have hInt := periodicWeakTraction_integrals A T η F_lp b_lp hw v
  have hVisc := periodicWeakTraction_viscous_eq hc η w.1 ψ v hvSnd
  have hPresTerm := periodicWeakTraction_pressure_eq hc w.2.fst ψ v hvSnd
  have hLHS_eq : periodicViscousForm hc η (w.1 : periodicH1Graph hc) v -
      (∫ x in tube h, (w.2.fst : PeriodicSourceLp h) x *
        divergenceOf (gradientOperator ((v : PeriodicSobolevJet h).snd x))) =
      ∫ x in fundamentalTube h,
        frobeniusPairing (stress η (liftField L p_fn x) (liftField L G_fn x) + liftField L 0 x)
          (fderiv ℝ (liftField L ψ) x) := by
    have hDψ : MemLp (fun x ↦ cartesianFrobenius (fderiv ℝ (liftField L ψ) x)) 2
        (volume.restrict (fundamentalTube h)) :=
      memLp_cartesianFrobenius_fderiv_fund hc ψ v hvSnd
    have hStressInt : IntegrableOn (fun x ↦ frobeniusPairing
          ((2 * η) • strain (liftField L G_fn x)) (fderiv ℝ (liftField L ψ) x))
        (fundamentalTube h) volume := by
      have hS1 : MemLp (fun x ↦ cartesianFrobenius ((2 * η) • strain (liftField L G_fn x))) 2
          (volume.restrict (fundamentalTube h)) := by
        have hS0 : MemLp (fun x ↦
            (2 * η) • cartesianFrobenius (strain (liftField L G_fn x))) 2
            (volume.restrict (fundamentalTube h)) :=
          ((memLp_cartesianFrobenius_strain hc w.1).comp_measurePreserving hPres).const_smul
            (2 * η)
        refine hS0.ae_eq ?_
        filter_upwards with x
        exact (map_smul cartesianFrobenius (2 * η) _).symm
      exact integrableOn_frobeniusPairing_fund hS1 hDψ
    have hPresInt : IntegrableOn (fun x ↦ frobeniusPairing
          (liftField L p_fn x • ContinuousLinearMap.id ℝ Cartesian) (fderiv ℝ (liftField L ψ) x))
        (fundamentalTube h) volume := by
      have hP1 : MemLp (fun x ↦ cartesianFrobenius (liftField L p_fn x • ContinuousLinearMap.id ℝ Cartesian)) 2
          (volume.restrict (fundamentalTube h)) := by
        change MemLp (cartesianFrobenius ∘ fun x ↦ liftField L p_fn x • ContinuousLinearMap.id ℝ Cartesian) 2
          (volume.restrict (fundamentalTube h))
        rw [memLp_cartesianFrobenius_iff]
        exact (((ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] Tensor →L[ℝ] Tensor).flip
          (ContinuousLinearMap.id ℝ Cartesian))).comp_memLp' hMemP
      exact integrableOn_frobeniusPairing_fund hP1 hDψ
    rw [hVisc, hPresTerm, ← integral_sub hStressInt hPresInt]
    refine setIntegral_congr_fun (measurableSet_fundamentalTube hc) fun x _ ↦ ?_
    have hStressDef : stress η (liftField L p_fn x) (liftField L G_fn x) + liftField L 0 x =
        (2 * η) • strain (liftField L G_fn x) - liftField L p_fn x • ContinuousLinearMap.id ℝ Cartesian := by
      have h0 : (liftField L (0 : PeriodicSpace L → Tensor) x) = 0 := rfl
      rw [h0, add_zero, stress]
      ext w i
      simp [sub_eq_add_neg]; ring
    rw [hStressDef, frobeniusPairing_sub]
  have hRHS_eq := periodicWeakTraction_rhs_eq hc hh1 hp T hF hb hbCont w.2.snd ψ
    (hψ.of_le (by simp)) v hvFst
  rw [← hLHS_eq, ← hRHS_eq]
  exact hInt

/-- The zero field satisfies `HolderData U 0 k β 0`. -/
theorem holderData_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {U : Set E} (hU : IsOpen U) (k : ℕ)
    {β : ℝ} (_hβ : 0 < β) :
    HolderData U (0 : E → F) k β 0 := by
  refine ⟨{
    isOpen := hU
    contDiffOn := contDiffOn_const
    jet := fun _ _ ↦ 0
    agree := fun j _ x hx ↦ by
      rw [show (0 : E → F) = fun (_ : E) ↦ (0 : F) from rfl, iteratedFDerivWithin_fun_zero]
      rfl
    continuous := fun _ _ ↦ continuousOn_const },
    fun _ ↦ 0, 0, ?_, by simp⟩
  exact {
    M_nonneg := fun _ _ ↦ le_rfl
    H_nonneg := le_rfl
    jet_le := fun _ _ _ _ ↦ by simp
    increment_le := fun x _ y _ _ ↦ by simp }

/-- `ForceBound Q β f B (m + 1)` reduces to `HolderData Q f m β B`. -/
theorem forceBound_of_holderData {Q : Set Cartesian} {β : ℝ} {f : Cartesian → Cartesian}
    {B : ℝ} {m : ℕ} (h : HolderData Q f m β B) :
    ForceBound Q β f B (m + 1) :=
  h

end PeriodicDataBridges

end

end DropFormation.Manuscript.S07.Lemma02HolderBridge
