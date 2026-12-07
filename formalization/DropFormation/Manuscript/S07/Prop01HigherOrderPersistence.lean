import DropFormation.Manuscript.S07.Prop01LocalAnalytic
import DropFormation.Manuscript.S07.Prop01TranslatedDataJets
import DropFormation.Manuscript.S07.Prop01AnalyticDataJets
import DropFormation.Manuscript.S07.Prop01AxialTranslationOrbit
import DropFormation.Manuscript.S07.Prop01GraphDerivativeFromEvaluation
import DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge

/-!
# Higher-order persistence for Proposition 7.1

Formalizes Clause 5 of `S07.Prop01Statement.statement`
(`reference/manuscript/proof-evolution.tex`, `hier:lwp`): for any `j : ℕ` and
positive initial datum `h₀ ∈ c^{j+3,ν}(𝕋_L)`, the unique maximal positive
Stokes evolution `(T, h)` lies in `C_t c^{j+3,ν} ∩ C_t^1 c^{j+2,ν}` on its full
maximal existence interval `[0, T)`.

Near `t = 0`, axial translations of `h₀` form a `C^j` curve in `c^{3,ν}`, and
parameter derivatives of the analytic local solution maps `S` and `dS` identify
the `j`-th spatial derivatives of `h` and `∂_t h` in `c^{3,ν}` and `c^{2,ν}`
via `Prop01AnalyticDataJets` and `AppA.Lemma05LittleHolderBridge`. On positive
times `(0, T)`, `ContDiffOn ℝ ∞` smoothness (`smooth_positive_time_of_maximal`)
embeds `h` and `∂_t h` directly into `smoothHolderProfiles` with `LittleHolder`
continuity and differentiability.
-/

namespace DropFormation.Manuscript.S07.Prop01HigherOrderPersistence

open Filter MeasureTheory Set
open scoped BigOperators ContDiff ENNReal Topology
open DropFormation.Manuscript.AppA.Lemma05Statement
open DropFormation.Manuscript.AppA.Lemma05LittleHolderBridge
open DropFormation.Manuscript.S07.Prop01AxialDerivative
open DropFormation.Manuscript.S07.Prop01AxialTranslation
open DropFormation.Manuscript.S07.Prop01AxialTranslationContinuity
open DropFormation.Manuscript.S07.Prop01AxialTranslationOrbit
open DropFormation.Manuscript.S07.Prop01TranslatedDataJets
open DropFormation.Manuscript.S07.Prop01AnalyticDataJets
open DropFormation.Manuscript.S07.Prop01GraphDerivativeFromEvaluation
open DropFormation.Manuscript.S07.Prop01LinearOperators
open DropFormation.Manuscript.S07.Prop01Statement
open DropFormation.Manuscript.S07.Prop01LocalAnalytic

noncomputable section

/-! ## Section 1: Lifting spatial jets and `c^{j+k,ν}` continuity on `[0, T₀]` -/

private def restrictPathCLM {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) :
    C(Set.Icc (0 : ℝ) b, E) →L[ℝ] C(Set.Icc (0 : ℝ) a, E) :=
  LinearMap.mkContinuous
    { toFun := fun v =>
        ⟨fun t => v ⟨t.1, Set.Icc_subset_Icc_right hab t.2⟩,
          v.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
      map_add' := fun _ _ => by ext; rfl
      map_smul' := fun _ _ => by ext; rfl }
    1
    (fun v => by
      rw [one_mul]
      refine (ContinuousMap.norm_le _ (norm_nonneg v)).2 fun t => ?_
      exact ContinuousMap.norm_coe_le_norm v ⟨t.1, Set.Icc_subset_Icc_right hab t.2⟩)

private theorem cast_littleHolder_apply {L α : ℝ} {m n : ℕ} (h : m = n)
    (f : LittleHolder L m α) (z : AddCircle L) :
    (h ▸ f : LittleHolder L n α) z = f z := by
  subst n
  rfl

private theorem norm_iteratedFDeriv_eq_abs_iteratedDeriv (n : ℕ) (f : ℝ → ℝ) (z : ℝ) :
    ‖iteratedFDeriv ℝ n f z‖ = |iteratedDeriv n f z| := by
  rw [← Real.norm_eq_abs, iteratedDeriv_eq_iteratedFDeriv]
  apply le_antisymm
  · rw [ContinuousMultilinearMap.opNorm_le_iff (norm_nonneg _)]
    intro m
    have hm : m = fun i => m i • (1 : ℝ) :=
      funext fun i => ((smul_eq_mul (m i) 1).trans (mul_one (m i))).symm
    rw [hm, ContinuousMultilinearMap.map_smul_univ, norm_smul, mul_comm]
    simp only [Real.norm_eq_abs, Finset.abs_prod, smul_eq_mul, mul_one, le_rfl]
  · simpa only [Real.norm_eq_abs, abs_one, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ n f z).le_opNorm (fun _ => (1 : ℝ))

private theorem norm_iteratedFDeriv_sub_eq_abs_iteratedDeriv_sub {m : ℕ}
    (u : ℝ → ℝ) (x y : ℝ) :
    ‖iteratedFDeriv ℝ m u x - iteratedFDeriv ℝ m u y‖ =
      |iteratedDeriv m u x - iteratedDeriv m u y| := by
  rw [iteratedDeriv_eq_iteratedFDeriv, iteratedDeriv_eq_iteratedFDeriv, ← Real.norm_eq_abs]
  apply le_antisymm
  · rw [ContinuousMultilinearMap.opNorm_le_iff (norm_nonneg _)]
    intro v
    have hv : v = fun i => v i • (1 : ℝ) :=
      funext fun i => ((smul_eq_mul (v i) 1).trans (mul_one (v i))).symm
    rw [hv, sub_apply, ContinuousMultilinearMap.map_smul_univ,
      ContinuousMultilinearMap.map_smul_univ, ← smul_sub, norm_smul, mul_comm]
    simp only [Real.norm_eq_abs, Finset.abs_prod, smul_eq_mul, mul_one, le_rfl]
  · simpa only [← sub_apply, Real.norm_eq_abs, abs_one, Finset.prod_const_one, mul_one] using
      (iteratedFDeriv ℝ m u x - iteratedFDeriv ℝ m u y).le_opNorm (fun _ => (1 : ℝ))

private theorem dist_addCircle_le (L x y : ℝ) :
    dist (x : AddCircle L) (y : AddCircle L) ≤ dist x y := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, QuotientAddGroup.norm_mk, dist_eq_norm]
  exact (Metric.infDist_le_dist_of_mem (AddSubgroup.zero_mem _)).trans_eq (dist_zero_right _)

private def closedPatchJetsOfContDiff {L : ℝ} {f : AddCircle L → ℝ} {m : ℕ}
    (hf : ContDiff ℝ m (liftCircle L f)) :
    ClosedPatchJets (univ : Set ℝ) (liftCircle L f) m where
  isOpen := isOpen_univ
  contDiffOn := hf.contDiffOn
  jet n z := iteratedFDeriv ℝ n (liftCircle L f) z
  agree _ _ _ _ := congrFun iteratedFDerivWithin_univ.symm _
  continuous n hn := (hf.continuous_iteratedFDeriv (by exact_mod_cast hn)).continuousOn

private theorem holderBudgetOfPeriodicContDiff {L ν : ℝ} [Fact (0 < L)]
    (_hν₀ : 0 ≤ ν) {f : AddCircle L → ℝ} {m : ℕ} (hf : ContDiff ℝ m (liftCircle L f))
    {H : ℝ} (hH : 0 ≤ H)
    (hInc : ∀ x y : ℝ, x ≠ y →
      ‖(closedPatchJetsOfContDiff hf).jet m x - (closedPatchJetsOfContDiff hf).jet m y‖ ≤
        H * dist x y ^ ν) :
    ∃ B : ℝ, HolderBudget (closedPatchJetsOfContDiff hf) ν B := by
  have hL : 0 < L := Fact.out
  have hBounds : ∀ n : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℝ,
      n ≤ m → ‖(closedPatchJetsOfContDiff hf).jet n z‖ ≤ M := by
    intro n
    by_cases hn : n ≤ m
    · have hCont : Continuous (circleJet L n f) :=
        hf.continuous_iteratedDeriv n (by exact_mod_cast hn)
      obtain ⟨C, hC⟩ :=
        ((circleJet_periodic L n f).isBounded_of_continuous hL.ne' hCont).exists_norm_le
      refine ⟨max 0 C, le_max_left _ _, fun z _ => ?_⟩
      change ‖iteratedFDeriv ℝ n (liftCircle L f) z‖ ≤ max 0 C
      rw [norm_iteratedFDeriv_eq_abs_iteratedDeriv]
      exact (hC _ (mem_range_self z)).trans (le_max_right _ _)
    · exact ⟨0, le_rfl, fun _ hBad => (hn hBad).elim⟩
  choose M hM0 hMBd using hBounds
  let B : ℝ := (∑ i ∈ Finset.range (m + 1), M i) + H
  refine ⟨B, M, H, ⟨fun n _ => hM0 n, hH, ?_, ?_⟩, le_rfl⟩
  · intro n hn x _
    exact hMBd n x hn
  · intro x _ y _ hxy
    exact hInc x y hxy

private theorem holderIncrement_le_dist_holderProfile {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 < ν) {k : ℕ} (g : LittleHolder L k ν) :
    ∀ x y : ℝ, x ≠ y →
      |circleJet L k g.val.val x - circleJet L k g.val.val y| ≤
        dist g.val 0 * dist x y ^ ν := by
  intro x y hxy
  by_cases hAdd : (x : AddCircle L) = (y : AddCircle L)
  · obtain ⟨n, hn⟩ := QuotientAddGroup.eq.mp hAdd
    have hyx : y = x + n • L := by
      have h1 : (n : ℝ) * L = -x + y := by
        simpa only [AddSubgroup.mem_zmultiples_iff, zsmul_eq_mul] using hn
      simp only [zsmul_eq_mul]
      linarith
    have hPer : circleJet L k g.val.val y = circleJet L k g.val.val x := by
      rw [hyx]
      exact (circleJet_periodic L k g.val.val).zsmul n x
    rw [hPer, sub_self, abs_zero]
    exact mul_nonneg dist_nonneg (Real.rpow_nonneg dist_nonneg _)
  · have hd : 0 < dist (x : AddCircle L) (y : AddCircle L) := dist_pos.mpr hAdd
    have hpow : 0 < dist (x : AddCircle L) (y : AddCircle L) ^ ν :=
      Real.rpow_pos_of_pos hd _
    have hIncE :
        ENNReal.ofReal |circleJet L k g.val.val x - circleJet L k g.val.val y| /
            ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ ν) ≤
          holderEDist L k ν g.val.val 0 := by
      refine le_trans ?_ le_add_self
      unfold holderIncrementEDist
      refine le_trans ?_ (le_iSup _ x)
      refine le_trans ?_ (le_iSup _ y)
      simp only [hAdd, ↓reduceIte, edist_dist, Real.dist_eq]
      have h0Const : ∀ w : ℝ, circleJet L k (0 : AddCircle L → ℝ) w = 0 := fun w => by
        change iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) w = 0
        rw [iteratedDeriv_const]
        split_ifs <;> rfl
      change ENNReal.ofReal |circleJet L k g.val.val x - circleJet L k g.val.val y| /
          ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ ν) ≤
        ENNReal.ofReal |(circleJet L k g.val.val x - circleJet L k g.val.val y) -
            (circleJet L k (0 : AddCircle L → ℝ) x -
              circleJet L k (0 : AddCircle L → ℝ) y)| /
          ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ ν)
      rw [h0Const x, h0Const y, sub_zero, sub_zero]
    rw [← ENNReal.ofReal_div_of_pos hpow] at hIncE
    have hEd : holderEDist L k ν g.val.val 0 = ENNReal.ofReal (dist g.val 0) :=
      edist_dist g.val 0
    rw [hEd] at hIncE
    have hReal := (div_le_iff₀ hpow).mp ((ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hIncE)
    exact hReal.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (dist_addCircle_le L x y) hν₀.le) dist_nonneg)

private theorem littleHolder_lift_of_jet {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 < ν) (hν₁ : ν < 1) {j k : ℕ}
    {f : AddCircle L → ℝ} (g : LittleHolder L k ν)
    (hf : ContDiff ℝ (j + k : ℕ) (liftCircle L f))
    (hjet : ∀ z : ℝ, liftCircle L g z = iteratedDeriv j (liftCircle L f) z) :
    ∃ f_lh : LittleHolder L (j + k) ν, ∀ z : AddCircle L, f_lh z = f z := by
  let H₀ : ℝ := dist g.val 0
  have hH₀ : 0 ≤ H₀ := dist_nonneg
  let J_top := closedPatchJetsOfContDiff g.val.property.1
  have hIncTop : ∀ x y : ℝ, x ≠ y → ‖J_top.jet k x - J_top.jet k y‖ ≤ H₀ * dist x y ^ ν := by
    intro x y hxy
    have hEqNorm : ‖J_top.jet k x - J_top.jet k y‖ =
        |circleJet L k g.val.val x - circleJet L k g.val.val y| :=
      norm_iteratedFDeriv_sub_eq_abs_iteratedDeriv_sub (liftCircle L g.val.val) x y
    rw [hEqNorm]
    exact holderIncrement_le_dist_holderProfile hν₀ g x y hxy
  obtain ⟨B_top, hJ_top⟩ := holderBudgetOfPeriodicContDiff hν₀.le g.val.property.1 hH₀ hIncTop
  have hMemTop : holderProfileOfClosedPatchJets hν₀.le J_top hJ_top ∈
      closure (smoothHolderProfiles L k ν) := by
    convert g.property using 1
    exact Subtype.ext rfl
  have hLittleTop : LittleTop J_top ν :=
    littleTop_of_littleHolder hν₀ hν₁ J_top hJ_top hMemTop
  let J_full := closedPatchJetsOfContDiff hf
  have hLiftJet : liftCircle L g = iteratedDeriv j (liftCircle L f) := funext hjet
  have hJetBridge : ∀ x y : ℝ,
      ‖J_full.jet (j + k) x - J_full.jet (j + k) y‖ = ‖J_top.jet k x - J_top.jet k y‖ := by
    intro x y
    have hComp (z : ℝ) : iteratedDeriv (j + k) (liftCircle L f) z =
        iteratedDeriv k (liftCircle L g) z := by
      rw [hLiftJet]
      simp only [iteratedDeriv_eq_iterate, Nat.add_comm j k, Function.iterate_add,
        Function.comp_apply]
    change ‖iteratedFDeriv ℝ (j + k) (liftCircle L f) x -
        iteratedFDeriv ℝ (j + k) (liftCircle L f) y‖ =
      ‖iteratedFDeriv ℝ k (liftCircle L g.val.val) x -
        iteratedFDeriv ℝ k (liftCircle L g.val.val) y‖
    rw [norm_iteratedFDeriv_sub_eq_abs_iteratedDeriv_sub (liftCircle L f) x y,
      norm_iteratedFDeriv_sub_eq_abs_iteratedDeriv_sub (liftCircle L g.val.val) x y,
      hComp x, hComp y]
  have hIncFull : ∀ x y : ℝ, x ≠ y →
      ‖J_full.jet (j + k) x - J_full.jet (j + k) y‖ ≤ H₀ * dist x y ^ ν := by
    intro x y hxy
    rw [hJetBridge x y]
    exact hIncTop x y hxy
  obtain ⟨B_full, hJ_full⟩ := holderBudgetOfPeriodicContDiff hν₀.le hf hH₀ hIncFull
  have hLittleFull : LittleTop J_full ν := by
    intro ε hε
    obtain ⟨δ, hδ, hBd⟩ := hLittleTop ε hε
    refine ⟨δ, hδ, fun x hx y hy hxy => ?_⟩
    rw [hJetBridge x y]
    exact hBd x hx y hy hxy
  have hMemFull := littleHolder_of_littleTop hν₀ hν₁ J_full hJ_full hLittleFull
  exact ⟨⟨holderProfileOfClosedPatchJets hν₀.le J_full hJ_full, hMemFull⟩, fun _ => rfl⟩

private theorem littleHolder_lift_continuous_of_analytic_orbit
    {L ν Tₐ : ℝ} [Fact (0 < L)] (hν₀ : 0 < ν) (hν₁ : ν < 1) (hTₐ : 0 < Tₐ)
    {j k : ℕ} (f₀ : LittleHolder L (3 + j) ν)
    {F : LittleHolder L 3 ν → C(Icc (0 : ℝ) Tₐ, LittleHolder L k ν)}
    (hF : AnalyticAt ℝ F (lowerAxialOrders (Fact.out : 0 < L) hν₀.le hν₁.le 3 j f₀))
    {u : ℝ → AddCircle L → ℝ}
    (hTranslate : ∀ (t : Icc (0 : ℝ) Tₐ) (z : ℝ),
      (fun s ↦ liftCircle L (F (translateLittleHolder s
        (lowerAxialOrders (Fact.out : 0 < L) hν₀.le hν₁.le 3 j f₀)) t) z) =ᶠ[𝓝 (0 : ℝ)]
        (fun s ↦ liftCircle L (u t) (z + s))) :
    ∃ U : ℝ → LittleHolder L (j + k) ν,
      ContinuousOn U (Icc 0 Tₐ) ∧
      ∀ t ∈ Icc 0 Tₐ, (fun z => U t z) = u t := by
  have hL : 0 < L := Fact.out
  let f₀₃ := lowerAxialOrders hL hν₀.le hν₁.le 3 j f₀
  let A (s : ℝ) : LittleHolder L 3 ν := translateLittleHolder s f₀₃
  have hA : ContDiff ℝ j A := contDiff_translateLittleHolder hL hν₀.le hν₁.le j f₀
  have hA0 : A 0 = f₀₃ := by
    apply Subtype.ext; apply Subtype.ext; funext z
    change translateLittleHolder 0 f₀₃ z = f₀₃ z
    simp only [translateLittleHolder_apply, AddCircle.coe_zero, add_zero]
  have hFA : ContDiffAt ℝ (j : ℕ∞ω) (F ∘ A) 0 := by
    have hF0 : AnalyticAt ℝ F (A 0) := by rwa [hA0]
    exact hF0.contDiffAt.comp 0 hA.contDiffAt
  have hCD : ∀ t : Icc (0 : ℝ) Tₐ, ContDiff ℝ ((j + k : ℕ) : ℕ∞ω) (liftCircle L (u t)) :=
    (spatial_jets_of_analytic_data_translation hL ⟨hν₀, hν₁⟩ f₀ hF hTranslate).1
  let W : ℕ → C(Icc (0 : ℝ) Tₐ, LittleHolder L k ν) :=
    fun n => iteratedDeriv n (F ∘ A) 0
  have hJetEval : ∀ n ≤ j, ∀ (t : Icc (0 : ℝ) Tₐ) (z : ℝ),
      liftCircle L (W n t) z = iteratedDeriv n (liftCircle L (u t)) z := by
    intro n hn t z
    exact iteratedDeriv_translatedData_eval (hFA.of_le (by exact_mod_cast hn)) hTranslate t z
  have hLiftPt : ∀ t : Icc (0 : ℝ) Tₐ,
      ∃ g : LittleHolder L (j + k) ν, ∀ z : AddCircle L, g z = u t z := fun t =>
    littleHolder_lift_of_jet hν₀ hν₁ (W j t)
      ((hCD t).of_le le_rfl) (hJetEval j le_rfl t)
  choose u_lh hu_lh using hLiftPt
  have huCont : Continuous u_lh := by
    rw [Metric.continuous_iff]
    intro t ε hε
    have hSumDist : ∀ t' : Icc (0 : ℝ) Tₐ,
        dist (u_lh t') (u_lh t) ≤
          (∑ n ∈ Finset.range j, dist (W n t') (W n t)) + dist (W j t') (W j t) := by
      intro t'
      have hED : edist (u_lh t') (u_lh t) ≤
          (∑ n ∈ Finset.range j, edist (W n t') (W n t)) + edist (W j t') (W j t) := by
        have hEqU : ∀ r : Icc (0 : ℝ) Tₐ, (u_lh r).val.val = u r := fun r => funext (hu_lh r)
        change holderEDist L (j + k) ν (u_lh t').val.val (u_lh t).val.val ≤ _
        rw [hEqU t', hEqU t]
        unfold holderEDist holderJetEDist
        rw [show j + k + 1 = j + (k + 1) by omega, Finset.sum_range_add]
        have hLow : ∑ n ∈ Finset.range j,
            ⨆ z : ℝ, edist (circleJet L n (u t') z) (circleJet L n (u t) z) ≤
            ∑ n ∈ Finset.range j, edist (W n t') (W n t) := by
          refine Finset.sum_le_sum fun n hn => iSup_le fun z => ?_
          have hnj : n ≤ j := (Finset.mem_range.mp hn).le
          change edist (iteratedDeriv n (liftCircle L (u t')) z)
              (iteratedDeriv n (liftCircle L (u t)) z) ≤
            holderEDist L k ν (W n t').val.val (W n t).val.val
          rw [← hJetEval n hnj t' z, ← hJetEval n hnj t z]
          have hBase := lipschitzWith_holderProfile_eval (L := L) (k := k) (α := ν) (z : AddCircle L)
          have hStep : edist (liftCircle L (W n t') z) (liftCircle L (W n t) z) ≤
              edist (W n t').val (W n t).val := by
            simpa only [ENNReal.coe_one, one_mul, liftCircle] using
              hBase (W n t').val (W n t).val
          exact hStep
        have hHigh : (∑ i ∈ Finset.range (k + 1),
              ⨆ z : ℝ, edist (circleJet L (j + i) (u t') z) (circleJet L (j + i) (u t) z)) +
            holderIncrementEDist L (j + k) ν (u t') (u t) =
            edist (W j t') (W j t) := by
          have hJetShift : ∀ i (r : Icc (0 : ℝ) Tₐ) (z : ℝ),
              circleJet L (j + i) (u r) z = circleJet L i (W j r).val.val z := by
            intro i r z
            change iteratedDeriv (j + i) (liftCircle L (u r)) z =
              iteratedDeriv i (liftCircle L (W j r)) z
            rw [funext (hJetEval j le_rfl r)]
            simp only [iteratedDeriv_eq_iterate, Nat.add_comm j i, Function.iterate_add,
              Function.comp_apply]
          have hJ1 : ∑ i ∈ Finset.range (k + 1),
              ⨆ z : ℝ, edist (circleJet L (j + i) (u t') z) (circleJet L (j + i) (u t) z) =
              holderJetEDist L k (W j t').val.val (W j t).val.val := by
            unfold holderJetEDist
            refine Finset.sum_congr rfl fun i _ => ?_
            congr 1; funext z
            rw [hJetShift i t' z, hJetShift i t z]
          have hJ2 : holderIncrementEDist L (j + k) ν (u t') (u t) =
              holderIncrementEDist L k ν (W j t').val.val (W j t).val.val := by
            unfold holderIncrementEDist
            congr 1; funext x; congr 1; funext y
            split_ifs
            · rfl
            · congr 1
              change edist (circleJet L (j + k) (u t') x - circleJet L (j + k) (u t') y)
                  (circleJet L (j + k) (u t) x - circleJet L (j + k) (u t) y) =
                edist (circleJet L k (W j t').val.val x - circleJet L k (W j t').val.val y)
                  (circleJet L k (W j t).val.val x - circleJet L k (W j t).val.val y)
              rw [hJetShift k t' x, hJetShift k t' y, hJetShift k t x, hJetShift k t y]
          rw [hJ1, hJ2]
          rfl
        rw [add_assoc, hHigh]
        exact add_le_add hLow le_rfl
      have hRhs :
          (∑ n ∈ Finset.range j, edist (W n t') (W n t)) + edist (W j t') (W j t) =
            ENNReal.ofReal
              ((∑ n ∈ Finset.range j, dist (W n t') (W n t)) + dist (W j t') (W j t)) := by
        simp only [edist_dist]
        rw [ENNReal.ofReal_add
            (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg,
          ENNReal.ofReal_sum_of_nonneg (fun _ _ => dist_nonneg)]
      rw [hRhs, edist_dist] at hED
      exact (ENNReal.ofReal_le_ofReal_iff
        (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg)).mp hED
    let Φ : Icc (0 : ℝ) Tₐ → ℝ :=
      fun t' => (∑ n ∈ Finset.range j, dist (W n t') (W n t)) + dist (W j t') (W j t)
    have hΦCont : Continuous Φ := by
      refine Continuous.add ?_ ((W j).continuous.dist continuous_const)
      exact continuous_finsetSum _ fun n _ => (W n).continuous.dist continuous_const
    have hΦ0 : Φ t = 0 := by simp [Φ]
    obtain ⟨δ, hδ, hBall⟩ := Metric.continuousAt_iff.mp hΦCont.continuousAt ε hε
    refine ⟨δ, hδ, fun t' ht' => (hSumDist t').trans_lt ?_⟩
    have h := hBall ht'
    rw [hΦ0, Real.dist_eq, sub_zero, abs_of_nonneg
      (add_nonneg (Finset.sum_nonneg fun _ _ => dist_nonneg) dist_nonneg)] at h
    exact h
  refine ⟨fun r => u_lh (projIcc 0 Tₐ hTₐ.le r),
    (huCont.comp continuous_projIcc).continuousOn, fun t ht => ?_⟩
  ext z
  change u_lh (projIcc 0 Tₐ hTₐ.le t) z = u t z
  rw [projIcc_of_mem hTₐ.le ht]
  exact hu_lh ⟨t, ht⟩ z

/-! ## Section 2: Smoothness in `c^{m,ν}` at positive times `(0, T)` -/

private theorem contDiffOn_fderiv_apply {F : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hF : ContDiffOn ℝ (↑(⊤ : ℕ∞)) F s) (v : ℝ × ℝ) :
    ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun x => fderiv ℝ F x v) s := by
  rw [contDiffOn_infty]
  intro m x hx
  have hAt : ContDiffAt ℝ (↑(⊤ : ℕ∞)) F x := (hF x hx).contDiffAt (hs.mem_nhds hx)
  have hFd : ContDiffAt ℝ m (fderiv ℝ F) x :=
    hAt.fderiv_right (m := (m : WithTop ℕ∞)) (by simp)
  exact (hFd.clm_apply contDiffAt_const).contDiffWithinAt

private def dzOp (F : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun x => fderiv ℝ F x (0, 1)

private theorem contDiffOn_dzOp_iter {F : ℝ × ℝ → ℝ} {s : Set (ℝ × ℝ)}
    (hs : IsOpen s) (hF : ContDiffOn ℝ (↑(⊤ : ℕ∞)) F s) :
    ∀ n : ℕ, ContDiffOn ℝ (↑(⊤ : ℕ∞)) (dzOp^[n] F) s
  | 0 => hF
  | n + 1 => by
    rw [Function.iterate_succ']
    exact contDiffOn_fderiv_apply hs (contDiffOn_dzOp_iter hs hF n) (0, 1)

private theorem iteratedDeriv_snd_eq_dzOp_iter {F : ℝ × ℝ → ℝ} {posTimes : Set ℝ}
    (hPos : IsOpen posTimes) (hF : ContDiffOn ℝ (↑(⊤ : ℕ∞)) F (posTimes ×ˢ univ)) :
    ∀ (n : ℕ) {t : ℝ}, t ∈ posTimes → ∀ (z : ℝ),
      iteratedDeriv n (fun x => F (t, x)) z = (dzOp^[n] F) (t, z)
  | 0, _, _, z => by simp
  | n + 1, t, ht, z => by
    rw [iteratedDeriv_succ]
    have hFun : (iteratedDeriv n fun w => F (t, w)) =
        fun x => (dzOp^[n] F) (t, x) :=
      funext fun x => iteratedDeriv_snd_eq_dzOp_iter hPos hF n ht x
    rw [hFun, Function.iterate_succ']
    have hsOpen : IsOpen (posTimes ×ˢ (univ : Set ℝ)) := hPos.prod isOpen_univ
    have hDiffAt : DifferentiableAt ℝ (dzOp^[n] F) (t, z) :=
      (((contDiffOn_dzOp_iter hsOpen hF n) (t, z) ⟨ht, mem_univ _⟩).contDiffAt
        (hsOpen.mem_nhds ⟨ht, mem_univ _⟩)).differentiableAt (by simp)
    have hPath : HasDerivAt (fun x : ℝ => (t, x)) ((0 : ℝ), (1 : ℝ)) z :=
      (hasDerivAt_const z t).prodMk (hasDerivAt_id z)
    have hComp := hDiffAt.hasFDerivAt.comp_hasDerivAt z hPath
    exact hComp.deriv

private theorem continuousOn_iteratedDeriv_snd {F : ℝ × ℝ → ℝ} {posTimes : Set ℝ}
    (hPos : IsOpen posTimes) (hF : ContDiffOn ℝ (↑(⊤ : ℕ∞)) F (posTimes ×ˢ univ))
    (n : ℕ) :
    ContinuousOn (fun tz : ℝ × ℝ => iteratedDeriv n (fun x => F (tz.1, x)) tz.2)
      (posTimes ×ˢ univ) := by
  have hsOpen : IsOpen (posTimes ×ˢ (univ : Set ℝ)) := hPos.prod isOpen_univ
  have hCont := (contDiffOn_dzOp_iter hsOpen hF n).continuousOn
  exact hCont.congr fun tz htz => iteratedDeriv_snd_eq_dzOp_iter hPos hF n htz.1 tz.2

private theorem smooth_littleHolder_of_contDiff {L ν : ℝ} [Fact (0 < L)]
    (hν₀ : 0 < ν) (hν₁ : ν < 1) {f : AddCircle L → ℝ} (m : ℕ)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f)) :
    ∃ g : LittleHolder L m ν, ∀ z : AddCircle L, g z = f z := by
  have hL : 0 < L := Fact.out
  let hp : HolderProfile L m ν :=
    HolderProfile.ofContDiffSucc hL hν₀.le hν₁.le (hf.of_le (WithTop.coe_le_coe.mpr le_top))
  have hSmooth : hp ∈ smoothHolderProfiles L m ν := hf
  exact ⟨⟨hp, subset_closure hSmooth⟩, fun _ => rfl⟩

private theorem continuousOn_posLittleHolder_of_smooth
    {L ν : ℝ} [Fact (0 < L)] (hν₀ : 0 < ν) (hν₁ : ν < 1)
    {posTimes : Set ℝ} (hPos : IsOpen posTimes) {u : ℝ → AddCircle L → ℝ}
    (hu : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ => liftCircle L (u tz.1) tz.2)
      (posTimes ×ˢ univ))
    (m : ℕ) :
    ∃ U : ℝ → LittleHolder L m ν,
      ContinuousOn U posTimes ∧ ∀ t ∈ posTimes, (fun z => U t z) = u t := by
  classical
  have hL : 0 < L := Fact.out
  have hsOpen : IsOpen (posTimes ×ˢ (univ : Set ℝ)) := hPos.prod isOpen_univ
  have hSlice : ∀ t ∈ posTimes, ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (u t)) := fun t ht => by
    rw [contDiffOn_infty] at hu
    rw [contDiff_infty]
    intro k
    have hPath : ContDiff ℝ k (fun x : ℝ => (t, x)) :=
      contDiff_const.prodMk contDiff_id
    exact (hu k).comp_contDiff hPath fun x => ⟨ht, mem_univ x⟩
  let U : ℝ → LittleHolder L m ν := fun t =>
    if ht : t ∈ posTimes then (smooth_littleHolder_of_contDiff hν₀ hν₁ m (hSlice t ht)).choose
    else 0
  have hUVal : ∀ t ∈ posTimes, ∀ z : AddCircle L, U t z = u t z := fun t ht z => by
    dsimp only [U]
    split_ifs
    exact (smooth_littleHolder_of_contDiff hν₀ hν₁ m (hSlice t ht)).choose_spec z
  refine ⟨U, ?_, fun t ht => funext (hUVal t ht)⟩
  intro t₀ ht₀
  obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hPos t₀ ht₀
  let a : ℝ := t₀ - r / 2
  let b : ℝ := t₀ + r / 2
  have haLt : a < t₀ := by dsimp [a]; linarith
  have hbGt : t₀ < b := by dsimp [b]; linarith
  have hIccSub : Icc a b ⊆ posTimes := fun t ⟨ht1, ht2⟩ => by
    refine hBall ?_
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    dsimp only [a, b] at ht1 ht2
    exact ⟨by linarith, by linarith⟩
  have hComp : IsCompact (Icc a b ×ˢ Icc (0 : ℝ) L) := isCompact_Icc.prod isCompact_Icc
  have hJoint : ∀ n : ℕ, ContinuousOn
      (fun tz : ℝ × ℝ => circleJet L n (u tz.1) tz.2) (Icc a b ×ˢ Icc (0 : ℝ) L) := fun n =>
    (continuousOn_iteratedDeriv_snd hPos hu n).mono (prod_mono hIccSub (subset_univ _))
  have hContAt : ContinuousAt U t₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    let η : ℝ := ε / ((m : ℝ) + 4)
    have hη : 0 < η := by positivity
    have hMod : ∀ n : Fin (m + 2), ∃ δ > 0, ∀ t ∈ Icc a b, |t - t₀| < δ →
        ∀ z ∈ Icc (0 : ℝ) L, |circleJet L n.1 (u t) z - circleJet L n.1 (u t₀) z| < η := by
      intro n
      have hUC := hComp.uniformContinuousOn_of_continuous (hJoint n.1)
      obtain ⟨δ, hδ, hUCDist⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
      refine ⟨δ, hδ, fun t ht hDist z hz => ?_⟩
      have hp : (t, z) ∈ Icc a b ×ˢ Icc (0 : ℝ) L := ⟨ht, hz⟩
      have hp0 : (t₀, z) ∈ Icc a b ×ˢ Icc (0 : ℝ) L := ⟨⟨haLt.le, hbGt.le⟩, hz⟩
      have hProd : dist (t, z) (t₀, z) < δ := by
        simpa only [Prod.dist_eq, Real.dist_eq, sub_self, abs_zero,
          max_eq_left (abs_nonneg (t - t₀))] using hDist
      simpa only [Real.dist_eq] using hUCDist (t, z) hp (t₀, z) hp0 hProd
    choose δ_n hδ_n hBd_n using hMod
    let δ₀ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_n
    have hδ₀ : 0 < δ₀ := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => hδ_n i
    let δ : ℝ := min (r / 2) δ₀
    refine ⟨δ, lt_min (half_pos hr) hδ₀, fun {t} ht => ?_⟩
    have hDistδ : |t - t₀| < δ := by simpa only [Real.dist_eq] using ht
    have hDistT : |t - t₀| < r / 2 := hDistδ.trans_le (min_le_left _ _)
    have hDistδ₀ : |t - t₀| < δ₀ := hDistδ.trans_le (min_le_right _ _)
    have htIcc : t ∈ Icc a b := by
      rcases abs_lt.mp hDistT with ⟨h1, h2⟩
      exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have htPos : t ∈ posTimes := hIccSub htIcc
    have hJetAll : ∀ n ≤ m + 1, ∀ z : ℝ,
        |circleJet L n (U t).val.val z - circleJet L n (U t₀).val.val z| ≤ η := by
      intro n hn z
      have hEqU : ∀ r ∈ posTimes, ∀ w, circleJet L n (U r).val.val w = circleJet L n (u r) w := by
        intro r hr w
        change iteratedDeriv n (liftCircle L (U r).val.val) w = iteratedDeriv n (liftCircle L (u r)) w
        rw [show liftCircle L (U r).val.val = liftCircle L (u r) from
          funext fun x => hUVal r hr (x : AddCircle L)]
      rw [hEqU t htPos z, hEqU t₀ ht₀ z]
      let k₀ : ℤ := ⌊z / L⌋
      let z₀ : ℝ := z - (k₀ : ℝ) * L
      have hz₀ : z₀ ∈ Icc 0 L := by
        have hDiv : (k₀ : ℝ) ≤ z / L ∧ z / L < (k₀ : ℝ) + 1 :=
          ⟨Int.floor_le _, Int.lt_floor_add_one _⟩
        constructor
        · have := (mul_le_mul_iff_left₀ hL).mpr hDiv.1
          rw [div_mul_cancel₀ z hL.ne'] at this
          dsimp only [z₀]; linarith
        · have := (mul_lt_mul_iff_left₀ hL).mpr hDiv.2
          rw [div_mul_cancel₀ z hL.ne'] at this
          dsimp only [z₀]; linarith [this]
      have hPer : ∀ r, circleJet L n (u r) z = circleJet L n (u r) z₀ := fun r => by
        have hzEq : z = z₀ + k₀ • L := by dsimp only [z₀, zsmul_eq_mul]; ring
        rw [hzEq]
        exact (circleJet_periodic L n (u r)).zsmul k₀ z₀
      rw [hPer t, hPer t₀]
      let i : Fin (m + 2) := ⟨n, Nat.lt_succ_iff.mpr hn⟩
      exact (hBd_n i t htIcc
        (hDistδ₀.trans_le (Finset.inf'_le δ_n (Finset.mem_univ i))) z₀ hz₀).le
    have hED := holderEDist_le_of_jet_bounds (L := L) (k := m) hν₀.le hν₁.le
      ((hSlice t htPos).of_le (WithTop.coe_le_coe.mpr le_top))
      ((hSlice t₀ ht₀).of_le (WithTop.coe_le_coe.mpr le_top)) hη.le
      (by
        intro n hn z
        have hEqU : ∀ r ∈ posTimes, liftCircle L (U r).val.val = liftCircle L (u r) :=
          fun r hr => funext fun x => hUVal r hr (x : AddCircle L)
        simpa only [circleJet, hEqU t htPos, hEqU t₀ ht₀] using hJetAll n hn z)
    have hEd' : holderEDist L m ν (U t).val.val (U t₀).val.val ≤
        ENNReal.ofReal (((m : ℝ) + 3) * η) := by
      have hEqU : ∀ r ∈ posTimes, (U r).val.val = u r := fun r hr => funext (hUVal r hr)
      rw [hEqU t htPos, hEqU t₀ ht₀]
      exact hED
    have hDistReal : dist (U t) (U t₀) ≤ ((m : ℝ) + 3) * η := by
      rw [show dist (U t) (U t₀) = (holderEDist L m ν (U t).val.val (U t₀).val.val).toReal from rfl]
      exact ENNReal.toReal_le_of_le_ofReal (by positivity) hEd'
    calc
      dist (U t) (U t₀) ≤ ((m : ℝ) + 3) * η := hDistReal
      _ < ((m : ℝ) + 4) * η := by nlinarith [hη]
      _ = ε := by dsimp [η]; field_simp
  exact hContAt.continuousWithinAt

/-! ## Section 3: Local `[0, Tₐ]` regularity and global patching for Clause 5 -/

private theorem hasHigherGraphTimeRegularity_of_local_and_pos
    {L : ℝ} [Fact (0 < L)] {j : ℕ} {ν Tₐ : ℝ} (hTₐ : 0 < Tₐ)
    {T : WithTop ℝ} (hTₐT : (Tₐ : WithTop ℝ) < T) {h : ℝ → AddCircle L → ℝ}
    {valsHi_loc : ℝ → LittleHolder L (j + 3) ν}
    {valsLo_loc derivLo_loc : ℝ → LittleHolder L (j + 2) ν}
    (hHi_loc : ContinuousOn valsHi_loc (Icc 0 Tₐ))
    (hLo_loc : ContinuousOn valsLo_loc (Icc 0 Tₐ))
    (hDer_loc : ContinuousOn derivLo_loc (Icc 0 Tₐ))
    (hVals_loc : ∀ t ∈ Icc 0 Tₐ,
      (fun z => valsHi_loc t z) = h t ∧ (fun z => valsLo_loc t z) = h t)
    (hHasDer_loc : ∀ t ∈ Icc 0 Tₐ, HasDerivWithinAt valsLo_loc (derivLo_loc t) (Icc 0 Tₐ) t)
    {valsHi_pos : ℝ → LittleHolder L (j + 3) ν}
    {valsLo_pos derivLo_pos : ℝ → LittleHolder L (j + 2) ν}
    (hHi_pos : ContinuousOn valsHi_pos {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < T})
    (hLo_pos : ContinuousOn valsLo_pos {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < T})
    (hDer_pos : ContinuousOn derivLo_pos {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < T})
    (hVals_pos : ∀ t ∈ {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < T},
      (fun z => valsHi_pos t z) = h t ∧ (fun z => valsLo_pos t z) = h t)
    (hHasDer_pos : ∀ t ∈ {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < T},
      HasDerivWithinAt valsLo_pos (derivLo_pos t) {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < T} t)
    (hDerAgree : ∀ t ∈ Ioo 0 Tₐ, derivLo_pos t = derivLo_loc t) :
    HasHigherGraphTimeRegularity {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T} j ν h := by
  let times : Set ℝ := {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T}
  let posTimes : Set ℝ := {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < T}
  let valsHi : ℝ → LittleHolder L (j + 3) ν := fun t =>
    if t ≤ 0 then valsHi_loc t else valsHi_pos t
  let valsLo : ℝ → LittleHolder L (j + 2) ν := fun t =>
    if t ≤ 0 then valsLo_loc t else valsLo_pos t
  let derivLo : ℝ → LittleHolder L (j + 2) ν := fun t =>
    if t ≤ 0 then derivLo_loc t else derivLo_pos t
  have hIcoSubTimes : Ico 0 Tₐ ⊆ times := fun t ht =>
    ⟨ht.1, (WithTop.coe_lt_coe.mpr ht.2).trans hTₐT⟩
  have hPosSubTimes : posTimes ⊆ times := fun _ ht => ⟨ht.1.le, ht.2⟩
  have hEqLocHi : EqOn valsHi valsHi_loc (Ico 0 Tₐ) := by
    intro t ht
    by_cases ht0 : t ≤ 0
    · simp only [valsHi, ht0, ↓reduceIte]
    · have htPos : t ∈ posTimes := ⟨lt_of_not_ge ht0, (WithTop.coe_lt_coe.mpr ht.2).trans hTₐT⟩
      simp only [valsHi, ht0, ↓reduceIte]
      exact littleHolder_ext fun z => by
        rw [congrFun (hVals_pos t htPos).1 z, congrFun (hVals_loc t (Ico_subset_Icc_self ht)).1 z]
  have hEqLocLo : EqOn valsLo valsLo_loc (Ico 0 Tₐ) := by
    intro t ht
    by_cases ht0 : t ≤ 0
    · simp only [valsLo, ht0, ↓reduceIte]
    · have htPos : t ∈ posTimes := ⟨lt_of_not_ge ht0, (WithTop.coe_lt_coe.mpr ht.2).trans hTₐT⟩
      simp only [valsLo, ht0, ↓reduceIte]
      exact littleHolder_ext fun z => by
        rw [congrFun (hVals_pos t htPos).2 z, congrFun (hVals_loc t (Ico_subset_Icc_self ht)).2 z]
  have hEqLocDer : EqOn derivLo derivLo_loc (Ico 0 Tₐ) := by
    intro t ht
    by_cases ht0 : t ≤ 0
    · simp only [derivLo, ht0, ↓reduceIte]
    · simp only [derivLo, ht0, ↓reduceIte]
      exact hDerAgree t ⟨lt_of_not_ge ht0, ht.2⟩
  have hEqPosHi : EqOn valsHi valsHi_pos posTimes := by
    intro t ht; simp only [valsHi, not_le.mpr ht.1, ↓reduceIte]
  have hEqPosLo : EqOn valsLo valsLo_pos posTimes := by
    intro t ht; simp only [valsLo, not_le.mpr ht.1, ↓reduceIte]
  have hEqPosDer : EqOn derivLo derivLo_pos posTimes := by
    intro t ht; simp only [derivLo, not_le.mpr ht.1, ↓reduceIte]
  have hNhdsLoc : ∀ t ∈ Ico 0 Tₐ, Ico 0 Tₐ ∈ 𝓝[times] t := fun t ht => by
    have hEqInt : times ∩ Iio Tₐ = Ico 0 Tₐ := by
      ext r; constructor
      · rintro ⟨⟨hr0, _⟩, hrTₐ⟩; exact ⟨hr0, hrTₐ⟩
      · rintro ⟨hr0, hrTₐ⟩; exact ⟨hIcoSubTimes ⟨hr0, hrTₐ⟩, hrTₐ⟩
    rw [← hEqInt]
    exact inter_mem_nhdsWithin times (isOpen_Iio.mem_nhds ht.2)
  have hNhdsPos : ∀ t ∈ posTimes, posTimes ∈ 𝓝[times] t := fun t ht => by
    have hEqInt : times ∩ Ioi 0 = posTimes := by
      ext r; constructor
      · rintro ⟨⟨_, hrT⟩, hr0⟩; exact ⟨hr0, hrT⟩
      · rintro ⟨hr0, hrT⟩; exact ⟨hPosSubTimes ⟨hr0, hrT⟩, hr0⟩
    rw [← hEqInt]
    exact inter_mem_nhdsWithin times (isOpen_Ioi.mem_nhds ht.1)
  have hNhdsEqLoc : ∀ t ∈ Ico 0 Tₐ, 𝓝[times] t = 𝓝[Ico 0 Tₐ] t := fun t ht => by
    have hEqInt : times ∩ Iio Tₐ = Ico 0 Tₐ := by
      ext r; constructor
      · rintro ⟨⟨hr0, _⟩, hrTₐ⟩; exact ⟨hr0, hrTₐ⟩
      · rintro ⟨hr0, hrTₐ⟩; exact ⟨hIcoSubTimes ⟨hr0, hrTₐ⟩, hrTₐ⟩
    rw [← hEqInt]
    exact (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_Iio.mem_nhds ht.2))).symm
  have hNhdsEqPos : ∀ t ∈ posTimes, 𝓝[times] t = 𝓝[posTimes] t := fun t ht => by
    have hEqInt : times ∩ Ioi 0 = posTimes := by
      ext r; constructor
      · rintro ⟨⟨_, hrT⟩, hr0⟩; exact ⟨hr0, hrT⟩
      · rintro ⟨hr0, hrT⟩; exact ⟨hPosSubTimes ⟨hr0, hrT⟩, hr0⟩
    rw [← hEqInt]
    exact (nhdsWithin_inter_of_mem' (mem_nhdsWithin_of_mem_nhds (isOpen_Ioi.mem_nhds ht.1))).symm
  refine ⟨valsHi, valsLo, derivLo, ?_, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases htTₐ : t < Tₐ
    · have htIco : t ∈ Ico 0 Tₐ := ⟨ht.1, htTₐ⟩
      have hc : ContinuousWithinAt valsHi_loc times t := by
        change Tendsto valsHi_loc (𝓝[times] t) (𝓝 (valsHi_loc t))
        rw [hNhdsEqLoc t htIco]
        exact (hHi_loc.mono Ico_subset_Icc_self) t htIco
      exact hc.congr_of_eventuallyEq
        (Eventually.mono (hNhdsLoc t htIco) fun _ hr => hEqLocHi hr) (hEqLocHi htIco)
    · have htPos : t ∈ posTimes := ⟨lt_of_lt_of_le hTₐ (not_lt.mp htTₐ), ht.2⟩
      have hc : ContinuousWithinAt valsHi_pos times t := by
        change Tendsto valsHi_pos (𝓝[times] t) (𝓝 (valsHi_pos t))
        rw [hNhdsEqPos t htPos]
        exact hHi_pos t htPos
      exact hc.congr_of_eventuallyEq
        (Eventually.mono (hNhdsPos t htPos) fun _ hr => hEqPosHi hr) (hEqPosHi htPos)
  · intro t ht
    by_cases htTₐ : t < Tₐ
    · have htIco : t ∈ Ico 0 Tₐ := ⟨ht.1, htTₐ⟩
      have hc : ContinuousWithinAt valsLo_loc times t := by
        change Tendsto valsLo_loc (𝓝[times] t) (𝓝 (valsLo_loc t))
        rw [hNhdsEqLoc t htIco]
        exact (hLo_loc.mono Ico_subset_Icc_self) t htIco
      exact hc.congr_of_eventuallyEq
        (Eventually.mono (hNhdsLoc t htIco) fun _ hr => hEqLocLo hr) (hEqLocLo htIco)
    · have htPos : t ∈ posTimes := ⟨lt_of_lt_of_le hTₐ (not_lt.mp htTₐ), ht.2⟩
      have hc : ContinuousWithinAt valsLo_pos times t := by
        change Tendsto valsLo_pos (𝓝[times] t) (𝓝 (valsLo_pos t))
        rw [hNhdsEqPos t htPos]
        exact hLo_pos t htPos
      exact hc.congr_of_eventuallyEq
        (Eventually.mono (hNhdsPos t htPos) fun _ hr => hEqPosLo hr) (hEqPosLo htPos)
  · intro t ht
    by_cases htTₐ : t < Tₐ
    · have htIco : t ∈ Ico 0 Tₐ := ⟨ht.1, htTₐ⟩
      have hc : ContinuousWithinAt derivLo_loc times t := by
        change Tendsto derivLo_loc (𝓝[times] t) (𝓝 (derivLo_loc t))
        rw [hNhdsEqLoc t htIco]
        exact (hDer_loc.mono Ico_subset_Icc_self) t htIco
      exact hc.congr_of_eventuallyEq
        (Eventually.mono (hNhdsLoc t htIco) fun _ hr => hEqLocDer hr) (hEqLocDer htIco)
    · have htPos : t ∈ posTimes := ⟨lt_of_lt_of_le hTₐ (not_lt.mp htTₐ), ht.2⟩
      have hc : ContinuousWithinAt derivLo_pos times t := by
        change Tendsto derivLo_pos (𝓝[times] t) (𝓝 (derivLo_pos t))
        rw [hNhdsEqPos t htPos]
        exact hDer_pos t htPos
      exact hc.congr_of_eventuallyEq
        (Eventually.mono (hNhdsPos t htPos) fun _ hr => hEqPosDer hr) (hEqPosDer htPos)
  · intro t ht
    by_cases ht0 : t ≤ 0
    · have htIcc : t ∈ Icc 0 Tₐ := ⟨ht.1, ht0.trans hTₐ.le⟩
      simpa only [valsHi, valsLo, ht0, ↓reduceIte] using hVals_loc t htIcc
    · have htPos : t ∈ posTimes := ⟨lt_of_not_ge ht0, ht.2⟩
      simpa only [valsHi, valsLo, ht0, ↓reduceIte] using hVals_pos t htPos
  · intro t ht
    by_cases htTₐ : t < Tₐ
    · have htIco : t ∈ Ico 0 Tₐ := ⟨ht.1, htTₐ⟩
      have hd : HasDerivWithinAt valsLo_loc (derivLo_loc t) times t := by
        change HasDerivAtFilter valsLo_loc (derivLo_loc t) (𝓝[times] t ×ˢ pure t)
        rw [hNhdsEqLoc t htIco]
        exact (hHasDer_loc t (Ico_subset_Icc_self htIco)).mono Ico_subset_Icc_self
      rw [hEqLocDer htIco]
      exact hd.congr_of_eventuallyEq
        (Eventually.mono (hNhdsLoc t htIco) fun _ hr => hEqLocLo hr) (hEqLocLo htIco)
    · have htPos : t ∈ posTimes := ⟨lt_of_lt_of_le hTₐ (not_lt.mp htTₐ), ht.2⟩
      have hd : HasDerivWithinAt valsLo_pos (derivLo_pos t) times t := by
        change HasDerivAtFilter valsLo_pos (derivLo_pos t) (𝓝[times] t ×ˢ pure t)
        rw [hNhdsEqPos t htPos]
        exact hHasDer_pos t htPos
      rw [hEqPosDer htPos]
      exact hd.congr_of_eventuallyEq
        (Eventually.mono (hNhdsPos t htPos) fun _ hr => hEqPosLo hr) (hEqPosLo htPos)

/-- **Clause 5 of Proposition 7.1 (`hier:lwp`)**: higher-order spatial regularity
`c^{j+3,ν}` of the positive initial datum persists as `C_t c^{j+3,ν} ∩ C_t^1 c^{j+2,ν}`
regularity of the unique maximal positive Stokes evolution on its entire maximal
existence interval `[0, T)`. -/
theorem higherOrderPersistence
    {L η γ ν : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL3 : Lemma03Statement.statement)
    (G : LittleHolder L 3 ν → LittleHolder L 2 ν)
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    (hGAn : ∀ h₀ : LittleHolder L 3 ν, (∀ z, 0 < h₀ z) → AnalyticAt ℝ G h₀) :
    ∀ (j : ℕ) (h₀ : LittleHolder L (j + 3) ν), (∀ z, 0 < h₀ z) →
      ∃ (T : WithTop ℝ) (h : ℝ → AddCircle L → ℝ),
        IsUniqueMaximalPositiveEvolution η γ ν T (fun z ↦ h₀ z) h ∧
        HasHigherGraphTimeRegularity {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T} j ν h := by
  classical
  have hL : 0 < L := Fact.out
  intro j h₀ hh₀
  let f₀ : LittleHolder L (3 + j) ν := (Nat.add_comm j 3 : j + 3 = 3 + j) ▸ h₀
  let h₀₃ : LittleHolder L 3 ν := lowerAxialOrders hL hν₀.le hν₁.le 3 j f₀
  have hh₀₃Eq : ∀ z : AddCircle L, h₀₃ z = h₀ z := fun z => by
    change lowerAxialOrders hL hν₀.le hν₁.le 3 j f₀ z = h₀ z
    rw [lowerAxialOrders_apply, cast_littleHolder_apply]
  have hh₀₃Pos : ∀ z : AddCircle L, 0 < h₀₃ z := fun z => by
    rw [hh₀₃Eq z]; exact hh₀ z
  obtain ⟨T, h, hMax⟩ := exists_unique_maximal_positive_evolution
    hη hγ hν₀ hν₁ hL3 hG hGAn h₀₃ hh₀₃Pos
  have hMaxOut : IsUniqueMaximalPositiveEvolution η γ ν T (fun z ↦ h₀ z) h := by
    simpa only [show (fun z => h₀₃ z) = (fun z => h₀ z) from funext hh₀₃Eq] using hMax
  have hSmooth := smooth_positive_time_of_maximal hη hγ hν₀ hν₁ hL3 hG hGAn hMax
  obtain ⟨T₀, hT₀, U, S, dS, hUOpen, hh₀₃U, hSAn, hdSAn, hSol⟩ :=
    local_analytic_solution_branch hη hγ hν₀ hν₁ hL3 hG hGAn h₀₃ hh₀₃Pos
  have hFin : ∃ T_fin : ℝ, 0 < T_fin ∧ (T_fin : WithTop ℝ) ≤ T := by
    cases T with
    | top => exact ⟨1, one_pos, le_top⟩
    | coe T_val => exact ⟨T_val, WithTop.coe_pos.mp hMax.1, le_rfl⟩
  obtain ⟨T_fin, hT_fin, hLeT⟩ := hFin
  let he_fin := hMax.2.1 T_fin hT_fin hLeT
  obtain ⟨v₃_h, v₂_h, deriv₂_h, _hv₃_h, _hv₂_h, _hderiv₂_h, hVals_h, hDer_h⟩ := he_fin.2.2.1
  let Tₐ : ℝ := min (T₀ / 2) (T_fin / 2)
  have hTₐ : 0 < Tₐ := lt_min (half_pos hT₀) (half_pos hT_fin)
  have hTₐT₀ : Tₐ ≤ T₀ := (min_le_left _ _).trans (half_le_self hT₀.le)
  have hTₐ_lt_T₀ : Tₐ < T₀ := (min_le_left _ _).trans_lt (half_lt_self hT₀)
  have hTₐ_lt_Tfin : Tₐ < T_fin := (min_le_right _ _).trans_lt (half_lt_self hT_fin)
  have hTₐT : (Tₐ : WithTop ℝ) < T :=
    lt_of_lt_of_le (WithTop.coe_lt_coe.mpr hTₐ_lt_Tfin) hLeT
  let T_ov : ℝ := min T₀ T_fin
  have hT_ov_pos : 0 < T_ov := lt_min hT₀ hT_fin
  have hTₐ_lt_ov : Tₐ < T_ov := lt_min hTₐ_lt_T₀ hTₐ_lt_Tfin
  have hT_ov_le_T₀ : T_ov ≤ T₀ := min_le_left _ _
  have hT_ov_le_Tfin : T_ov ≤ T_fin := min_le_right _ _
  let Sₐ : LittleHolder L 3 ν → C(Icc (0 : ℝ) Tₐ, LittleHolder L 3 ν) :=
    fun g => restrictPathCLM hTₐT₀ (S g)
  let dSₐ : LittleHolder L 3 ν → C(Icc (0 : ℝ) Tₐ, LittleHolder L 2 ν) :=
    fun g => restrictPathCLM hTₐT₀ (dS g)
  have hSₐAn : AnalyticAt ℝ Sₐ h₀₃ :=
    ((restrictPathCLM (E := LittleHolder L 3 ν) hTₐT₀).analyticAt (S h₀₃)).comp
      (f := S) hSAn
  have hdSₐAn : AnalyticAt ℝ dSₐ h₀₃ :=
    ((restrictPathCLM (E := LittleHolder L 2 ν) hTₐT₀).analyticAt (dS h₀₃)).comp
      (f := dS) hdSAn
  have hNearU : ∀ᶠ s : ℝ in 𝓝 0, translateLittleHolder s h₀₃ ∈ U := by
    have hCont := (continuous_translateLittleHolder (L := L) (k := 3) (α := ν) hL hν₀.le hν₁.le h₀₃)
    have h0 : translateLittleHolder 0 h₀₃ ∈ U := by
      have heq : translateLittleHolder 0 h₀₃ = h₀₃ := by
        apply Subtype.ext; apply Subtype.ext; funext z
        change translateLittleHolder 0 h₀₃ z = h₀₃ z
        simp only [translateLittleHolder_apply, AddCircle.coe_zero, add_zero]
      rwa [heq]
    exact hCont.continuousAt.tendsto (hUOpen.mem_nhds h0)
  have hTransBoth : ∀ᶠ s : ℝ in 𝓝 0, ∀ (t : Icc (0 : ℝ) Tₐ) (z : ℝ),
      liftCircle L (Sₐ (translateLittleHolder s h₀₃) t) z = liftCircle L (h t) (z + s) ∧
      liftCircle L (dSₐ (translateLittleHolder s h₀₃) t) z =
        liftCircle L (fun x => deriv₂_h t x) (z + s) := by
    filter_upwards [hNearU] with s hsU t z
    let g_s := translateLittleHolder s h₀₃
    obtain ⟨_, T₁, w, hT₀T₁, hw, hSvals, hSder⟩ := hSol g_s hsU
    have hOv1 : IsPositiveStokesEvolution η γ ν T_ov (fun x => g_s x) w :=
      hw.restrict (hT_ov_le_T₀.trans hT₀T₁.le)
    have hTrans_fin : IsPositiveStokesEvolution η γ ν T_fin (axialTranslate s (fun x => h₀₃ x))
        (fun τ => axialTranslate s (h τ)) :=
      isPositiveStokesEvolution_axialTranslate he_fin s
    have hInitEq : axialTranslate s (fun x => h₀₃ x) = fun x => g_s x := by
      funext x
      simp only [axialTranslate, g_s, translateLittleHolder_apply]
    have hOv2 : IsPositiveStokesEvolution η γ ν T_ov (fun x => g_s x)
        (fun τ => axialTranslate s (h τ)) := by
      rw [← hInitEq]
      exact hTrans_fin.restrict hT_ov_le_Tfin
    have hOvAgree : EqOn w (fun τ => axialTranslate s (h τ)) (Ico 0 (min T_ov T_ov)) :=
      positiveStokesOverlapUnique hη hγ hν₀ hν₁ hL3 hG hGAn hOv1 hOv2
    have hIccSubOv : Icc 0 Tₐ ⊆ Ico 0 (min T_ov T_ov) := fun r hr =>
      ⟨hr.1, hr.2.trans_lt (by simpa only [min_self] using hTₐ_lt_ov)⟩
    have hSgEq : ∀ (r : ℝ) (hr : r ∈ Icc 0 Tₐ) (x : ℝ),
        liftCircle L (S g_s ⟨r, Icc_subset_Icc_right hTₐT₀ hr⟩) x =
          liftCircle L (h r) (x + s) := by
      intro r hr x
      have hr₀ : r ∈ Icc 0 T₀ := Icc_subset_Icc_right hTₐT₀ hr
      change liftCircle L (S g_s ⟨r, hr₀⟩) x = liftCircle L (h r) (x + s)
      change (S g_s ⟨r, hr₀⟩) (x : AddCircle L) = h r ((x + s : ℝ) : AddCircle L)
      rw [congrFun (hSvals ⟨r, hr₀⟩) (x : AddCircle L), hOvAgree (hIccSubOv hr)]
      change h r ((x : AddCircle L) + (s : AddCircle L)) = h r ((x + s : ℝ) : AddCircle L)
      rw [AddCircle.coe_add]
    have hVal1 : liftCircle L (Sₐ g_s t) z = liftCircle L (h t) (z + s) :=
      hSgEq t.1 t.2 z
    have hDer1 : HasDerivWithinAt (fun r => liftCircle L (h r) (z + s))
        (liftCircle L (dSₐ g_s t) z) (Icc 0 Tₐ) t.1 := by
      have ht₀ : (t : ℝ) ∈ Icc 0 T₀ := Icc_subset_Icc_right hTₐT₀ t.2
      have hD0 := (hSder ⟨t.1, ht₀⟩).mono (Icc_subset_Icc_right hTₐT₀)
      have hEval := (evalLiftCLM L 2 ν z).hasFDerivAt.comp_hasDerivWithinAt t.1 hD0
      refine hEval.congr (fun r hr => ?_) ?_
      · dsimp only [Function.comp_def, evalLiftCLM_apply]
        have hr₀ : r ∈ Icc 0 T₀ := Icc_subset_Icc_right hTₐT₀ hr
        change liftCircle L (h r) (z + s) =
          liftCircle L (fun w => S g_s (projIcc 0 T₀ hT₀.le r) w) z
        rw [projIcc_of_mem hT₀.le hr₀]
        exact (hSgEq r hr z).symm
      · dsimp only [Function.comp_def, evalLiftCLM_apply, IccExtend]
        rw [projIcc_of_mem hT₀.le ht₀]
        change liftCircle L (h t.1) (z + s) =
          (lowerAxialOrder hL hν₀.le hν₁.le (S g_s ⟨t.1, ht₀⟩)) (z : AddCircle L)
        rw [lowerAxialOrder_apply]
        exact (hSgEq t.1 t.2 z).symm
    have hDer2 : HasDerivWithinAt (fun r => liftCircle L (h r) (z + s))
        (liftCircle L (deriv₂_h t) (z + s)) (Icc 0 Tₐ) t.1 := by
      have hIccSubFin : Icc 0 Tₐ ⊆ Ico 0 T_fin := fun r hr =>
        ⟨hr.1, hr.2.trans_lt hTₐ_lt_Tfin⟩
      have hD := (hDer_h t.1 (hIccSubFin t.2)).mono hIccSubFin
      have hEval := (evalLiftCLM L 2 ν (z + s)).hasFDerivAt.comp_hasDerivWithinAt t.1 hD
      refine hEval.congr (fun r hr => ?_) ?_
      · dsimp only [Function.comp_def, evalLiftCLM_apply]
        exact congrFun (hVals_h r (hIccSubFin hr)).2.symm ((z + s : ℝ) : AddCircle L)
      · dsimp only [Function.comp_def, evalLiftCLM_apply]
        exact congrFun (hVals_h t.1 (hIccSubFin t.2)).2.symm ((z + s : ℝ) : AddCircle L)
    have hSameDer : liftCircle L (dSₐ g_s t) z =
        liftCircle L (fun x => deriv₂_h t x) (z + s) :=
      (hDer1.derivWithin (uniqueDiffOn_Icc hTₐ t.1 t.2)).symm.trans
        (hDer2.derivWithin (uniqueDiffOn_Icc hTₐ t.1 t.2))
    exact ⟨hVal1, hSameDer⟩
  have hTransS : ∀ (t : Icc (0 : ℝ) Tₐ) (z : ℝ),
      (fun s => liftCircle L (Sₐ (translateLittleHolder s h₀₃) t) z) =ᶠ[𝓝 0]
        fun s => liftCircle L (h t) (z + s) := fun t z =>
    hTransBoth.mono fun _ h => (h t z).1
  have hTransDS : ∀ (t : Icc (0 : ℝ) Tₐ) (z : ℝ),
      (fun s => liftCircle L (dSₐ (translateLittleHolder s h₀₃) t) z) =ᶠ[𝓝 0]
        fun s => liftCircle L (fun x => deriv₂_h t x) (z + s) := fun t z =>
    hTransBoth.mono fun _ h => (h t z).2
  obtain ⟨valsHi_loc, hHi_loc, hValsHi_loc⟩ :=
    littleHolder_lift_continuous_of_analytic_orbit hν₀ hν₁ hTₐ f₀ (u := h) hSₐAn hTransS
  obtain ⟨derivLo_loc, hDer_loc, hValsDer_loc⟩ :=
    littleHolder_lift_continuous_of_analytic_orbit hν₀ hν₁ hTₐ f₀
      (u := fun t x => deriv₂_h t x) hdSₐAn hTransDS
  let valsLo_loc : ℝ → LittleHolder L (j + 2) ν :=
    fun t => lowerAxialOrder hL hν₀.le hν₁.le (valsHi_loc t)
  have hLo_loc : ContinuousOn valsLo_loc (Icc 0 Tₐ) :=
    (lowerAxialOrder hL hν₀.le hν₁.le).continuous.comp_continuousOn hHi_loc
  have hVals_loc : ∀ t ∈ Icc 0 Tₐ,
      (fun z => valsHi_loc t z) = h t ∧ (fun z => valsLo_loc t z) = h t := fun t ht =>
    ⟨hValsHi_loc t ht, by
      funext z
      exact hValsHi_loc t ht ▸ (lowerAxialOrder_apply hL hν₀.le hν₁.le (valsHi_loc t) z)⟩
  have hHasDer_loc : ∀ t ∈ Icc 0 Tₐ,
      HasDerivWithinAt valsLo_loc (derivLo_loc t) (Icc 0 Tₐ) t := fun t ht => by
    refine hasDerivWithinAt_of_liftCircle_hasDerivAt hLo_loc hDer_loc (fun z s hs => ?_) ht
    have hsFin : s ∈ Ico 0 T_fin := ⟨hs.1.le, lt_trans hs.2 hTₐ_lt_Tfin⟩
    have hOpenIoo : Ioo 0 Tₐ ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
    have hDerWithin : HasDerivWithinAt (fun r => liftCircle L (v₂_h r) z)
        (liftCircle L (deriv₂_h s) z) (Ico 0 T_fin) s :=
      (evalLiftCLM L 2 ν z).hasFDerivAt.comp_hasDerivWithinAt s (hDer_h s hsFin)
    have hDerAt : HasDerivAt (fun r => liftCircle L (h r) z)
        (liftCircle L (deriv₂_h s) z) s := by
      have hSub : HasDerivWithinAt (fun r => liftCircle L (v₂_h r) z)
          (liftCircle L (deriv₂_h s) z) (Ioo 0 Tₐ) s :=
        hDerWithin.mono fun r hr => ⟨hr.1.le, lt_trans hr.2 hTₐ_lt_Tfin⟩
      have hAt0 : HasDerivAt (fun r => liftCircle L (v₂_h r) z)
          (liftCircle L (deriv₂_h s) z) s :=
        hSub.hasDerivAt hOpenIoo
      refine hAt0.congr_of_eventuallyEq (Eventually.mono hOpenIoo fun r hr => ?_)
      exact congrFun (hVals_h r ⟨hr.1.le, lt_trans hr.2 hTₐ_lt_Tfin⟩).2.symm (z : AddCircle L)
    have hDerEq : liftCircle L (derivLo_loc s) z = liftCircle L (deriv₂_h s) z :=
      congrFun (hValsDer_loc s (Ioo_subset_Icc_self hs)) (z : AddCircle L)
    rw [hDerEq]
    refine hDerAt.congr_of_eventuallyEq (Eventually.mono hOpenIoo fun r hr => ?_)
    exact congrFun (hVals_loc r (Ioo_subset_Icc_self hr)).2 (z : AddCircle L)
  -- Positive times `(0, T)`
  let posTimes : Set ℝ := {t : ℝ | 0 < t ∧ (t : WithTop ℝ) < T}
  have hPosOpen : IsOpen posTimes := by
    have hEq : posTimes = Ioi (0 : ℝ) ∩ {t : ℝ | (t : WithTop ℝ) < T} := rfl
    have hOpenLT : IsOpen {t : ℝ | (t : WithTop ℝ) < T} := by
      cases T with
      | top => simp [WithTop.coe_lt_top]
      | coe T_val =>
        rw [show {t : ℝ | (t : WithTop ℝ) < (T_val : WithTop ℝ)} = Iio T_val from by
          ext; exact WithTop.coe_lt_coe]
        exact isOpen_Iio
    exact isOpen_Ioi.inter hOpenLT
  let F_tz : ℝ × ℝ → ℝ := fun tz => liftCircle L (h tz.1) tz.2
  have hF_tz_cd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) F_tz (posTimes ×ˢ univ) := by
    simpa only [F_tz] using hSmooth.mono fun tz htz => htz.1
  let dt_h : ℝ → AddCircle L → ℝ := fun t z => deriv (fun τ => h τ z) t
  have hG_cd : ContDiffOn ℝ (↑(⊤ : ℕ∞)) (fun tz : ℝ × ℝ => liftCircle L (dt_h tz.1) tz.2)
      (posTimes ×ˢ univ) := by
    have hsOpen : IsOpen (posTimes ×ˢ (univ : Set ℝ)) := hPosOpen.prod isOpen_univ
    refine (contDiffOn_fderiv_apply hsOpen hF_tz_cd (1, 0)).congr fun tz htz => ?_
    have hDiffAt : DifferentiableAt ℝ F_tz tz :=
      ((hF_tz_cd tz htz).contDiffAt (hsOpen.mem_nhds htz)).differentiableAt (by simp)
    have hPath : HasDerivAt (fun τ : ℝ => (τ, tz.2)) ((1 : ℝ), (0 : ℝ)) tz.1 :=
      (hasDerivAt_id tz.1).prodMk (hasDerivAt_const tz.1 tz.2)
    have hComp := hDiffAt.hasFDerivAt.comp_hasDerivAt tz.1 hPath
    exact hComp.deriv
  obtain ⟨valsHi_pos, hHi_pos, hValsHi_pos⟩ :=
    continuousOn_posLittleHolder_of_smooth hν₀ hν₁ hPosOpen hF_tz_cd (j + 3)
  obtain ⟨derivLo_pos, hDer_pos, hValsDer_pos⟩ :=
    continuousOn_posLittleHolder_of_smooth hν₀ hν₁ hPosOpen hG_cd (j + 2)
  let valsLo_pos : ℝ → LittleHolder L (j + 2) ν :=
    fun t => lowerAxialOrder hL hν₀.le hν₁.le (valsHi_pos t)
  have hLo_pos : ContinuousOn valsLo_pos posTimes :=
    (lowerAxialOrder hL hν₀.le hν₁.le).continuous.comp_continuousOn hHi_pos
  have hVals_pos : ∀ t ∈ posTimes,
      (fun z => valsHi_pos t z) = h t ∧ (fun z => valsLo_pos t z) = h t := fun t ht =>
    ⟨hValsHi_pos t ht, by
      funext z
      exact hValsHi_pos t ht ▸ (lowerAxialOrder_apply hL hν₀.le hν₁.le (valsHi_pos t) z)⟩
  have hHasDer_pos : ∀ t ∈ posTimes,
      HasDerivWithinAt valsLo_pos (derivLo_pos t) posTimes t := fun t ht => by
    obtain ⟨r, hr, hBall⟩ := Metric.isOpen_iff.mp hPosOpen t ht
    let a : ℝ := t - r / 2
    let b : ℝ := t + r / 2
    have hIccSub : Icc a b ⊆ posTimes := fun τ hτ =>
      hBall (by
        rcases hτ with ⟨hτ1, hτ2⟩
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        constructor <;> dsimp [a, b] at hτ1 hτ2 <;> linarith)
    have htIoo : t ∈ Ioo a b := ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have htIcc : t ∈ Icc a b := Ioo_subset_Icc_self htIoo
    have hDerIcc : HasDerivWithinAt valsLo_pos (derivLo_pos t) (Icc a b) t := by
      refine hasDerivWithinAt_of_liftCircle_hasDerivAt (hLo_pos.mono hIccSub)
        (hDer_pos.mono hIccSub) (fun z s hs => ?_) htIcc
      have hsPos : s ∈ posTimes := hIccSub (Ioo_subset_Icc_self hs)
      have hsOpen : IsOpen (posTimes ×ˢ (univ : Set ℝ)) := hPosOpen.prod isOpen_univ
      have hDiffAt : DifferentiableAt ℝ F_tz (s, z) :=
        ((hF_tz_cd (s, z) ⟨hsPos, mem_univ _⟩).contDiffAt
          (hsOpen.mem_nhds ⟨hsPos, mem_univ _⟩)).differentiableAt (by simp)
      have hPath : HasDerivAt (fun τ : ℝ => (τ, z)) ((1 : ℝ), (0 : ℝ)) s :=
        (hasDerivAt_id s).prodMk (hasDerivAt_const s z)
      have hComp := hDiffAt.hasFDerivAt.comp_hasDerivAt s hPath
      have hDerS : HasDerivAt (fun τ => liftCircle L (h τ) z) (liftCircle L (dt_h s) z) s := by
        change HasDerivAt (F_tz ∘ fun τ => (τ, z)) (deriv (F_tz ∘ fun τ => (τ, z)) s) s
        rw [hComp.deriv]
        exact hComp
      have hOpenS : Ioo a b ∈ 𝓝 s := isOpen_Ioo.mem_nhds hs
      have hDerEq : liftCircle L (derivLo_pos s) z = liftCircle L (dt_h s) z :=
        congrFun (hValsDer_pos s hsPos) (z : AddCircle L)
      rw [hDerEq]
      refine hDerS.congr_of_eventuallyEq (Eventually.mono hOpenS fun τ hτ => ?_)
      exact congrFun (hVals_pos τ (hIccSub (Ioo_subset_Icc_self hτ))).2 (z : AddCircle L)
    exact (hDerIcc.hasDerivAt (Icc_mem_nhds htIoo.1 htIoo.2)).hasDerivWithinAt
  have hDerAgree : ∀ t ∈ Ioo 0 Tₐ, derivLo_pos t = derivLo_loc t := fun t ht => by
    have htPos : t ∈ posTimes := ⟨ht.1, (WithTop.coe_lt_coe.mpr ht.2).trans hTₐT⟩
    have htFin : t ∈ Ico 0 T_fin := ⟨ht.1.le, lt_trans ht.2 hTₐ_lt_Tfin⟩
    refine littleHolder_ext_lift fun z => ?_
    have hLHS : liftCircle L (derivLo_pos t) z = dt_h t (z : AddCircle L) :=
      congrFun (hValsDer_pos t htPos) (z : AddCircle L)
    have hRHS : liftCircle L (derivLo_loc t) z = deriv₂_h t (z : AddCircle L) :=
      congrFun (hValsDer_loc t (Ioo_subset_Icc_self ht)) (z : AddCircle L)
    rw [hLHS, hRHS]
    have hOpenIoo : Ioo 0 Tₐ ∈ 𝓝 t := isOpen_Ioo.mem_nhds ht
    have hD1 : HasDerivWithinAt (fun r => liftCircle L (v₂_h r) z)
        (liftCircle L (deriv₂_h t) z) (Ico 0 T_fin) t :=
      (evalLiftCLM L 2 ν z).hasFDerivAt.comp_hasDerivWithinAt t (hDer_h t htFin)
    have hD2 : HasDerivAt (fun r => liftCircle L (h r) z)
        (liftCircle L (deriv₂_h t) z) t := by
      have hSub : HasDerivWithinAt (fun r => liftCircle L (v₂_h r) z)
          (liftCircle L (deriv₂_h t) z) (Ioo 0 Tₐ) t :=
        hD1.mono fun r hr => ⟨hr.1.le, lt_trans hr.2 hTₐ_lt_Tfin⟩
      refine (hSub.hasDerivAt hOpenIoo).congr_of_eventuallyEq (Eventually.mono hOpenIoo fun r hr => ?_)
      exact congrFun (hVals_h r ⟨hr.1.le, lt_trans hr.2 hTₐ_lt_Tfin⟩).2.symm (z : AddCircle L)
    exact hD2.deriv
  refine ⟨T, h, hMaxOut, hasHigherGraphTimeRegularity_of_local_and_pos hTₐ hTₐT
    hHi_loc hLo_loc hDer_loc hVals_loc hHasDer_loc
    hHi_pos hLo_pos hDer_pos hVals_pos hHasDer_pos hDerAgree⟩

end

end DropFormation.Manuscript.S07.Prop01HigherOrderPersistence
