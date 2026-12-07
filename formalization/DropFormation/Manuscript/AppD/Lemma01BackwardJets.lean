import DropFormation.Manuscript.AppD.Lemma01WeakEvolution
import DropFormation.Manuscript.AppD.Lemma01WeakJets
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Backward tests in the compact-frequency jet space of Lemma D.1

The backward multiplier is the pointwise exponential of the frequency jet
of the integrated symbol. Its integral equation is obtained by evaluating
each jet, applying the ordinary chain rule and absolute continuity in time,
and returning to the normed space of jets.
-/

set_option autoImplicit false

open Filter MeasureTheory Set
open scoped Interval Topology NNReal

namespace DropFormation.Manuscript.AppD.Lemma01WeakJets

open DropFormation.Manuscript.AppD.Lemma01WeakEvolution

noncomputable def expJet (q : Jet) : Jet :=
  (Complex.exp q.1, Complex.exp q.1 * q.2.1, Complex.exp q.1 * (q.2.2 + q.2.1 ^ 2))

noncomputable def expJets {R : ℝ} (q : JetSpace R) : JetSpace R where
  toFun x := expJet (q x)
  continuous_toFun := by unfold expJet; fun_prop

@[simp]
theorem expJets_apply {R : ℝ} (q : JetSpace R) (x : Icc (-R) R) : expJets q x = expJet (q x) := rfl

theorem continuous_expJets {R : ℝ} : Continuous (expJets : JetSpace R → JetSpace R) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  simp only [Function.uncurry_def, expJets_apply]
  unfold expJet
  fun_prop

theorem expJets_jetEmbedding {R : ℝ} {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) :
    expJets (jetEmbedding R f hf) = jetEmbedding R (fun x => Complex.exp (f x)) hf.cexp := by
  have hd := hf.differentiable (by norm_num)
  have hdf := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hfirst : deriv (fun x => Complex.exp (f x)) = fun x => Complex.exp (f x) * deriv f x :=
    funext fun x => (hd x).hasDerivAt.cexp.deriv
  ext x <;> simp only [expJets_apply, jetEmbedding_apply, expJet, hfirst]
  change _ = deriv ((fun x => Complex.exp (f x)) * deriv f) x.1
  rw [((hd x.1).hasDerivAt.cexp.mul (hdf x.1).hasDerivAt).deriv]
  ring

private theorem jetMul_assoc (p q r : Jet) : jetMul (jetMul p q) r = jetMul p (jetMul q r) := by
  ext <;> simp [jetMul] <;> ring

private noncomputable def jetMul_constCLM (φ : Jet) : Jet →L[ℝ] Jet := by
  have hmul : IsBoundedBilinearMap ℝ (fun p : Jet × Jet => jetMul p.1 p.2) := by
    refine ⟨?_, ?_, ?_, ?_, 4, by norm_num, norm_jetMul_le⟩
    all_goals intros; ext <;> simp [jetMul, Complex.real_smul] <;> ring
  exact (hmul.isBoundedLinearMap_left φ).toContinuousLinearMap

private theorem contDiff_expJet : ContDiff ℝ 1 expJet := by
  let fst := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
  let snd := ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)
  have h₀ : ContDiff ℝ 1 (fun p : Jet => Complex.exp p.1) := fst.contDiff.cexp
  have h₁ : ContDiff ℝ 1 (fun p : Jet => p.2.1) := ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp snd).contDiff
  have h₂ : ContDiff ℝ 1 (fun p : Jet => p.2.2) := ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp snd).contDiff
  exact h₀.prodMk ((h₀.mul h₁).prodMk (h₀.mul (h₂.add (h₁.pow 2))))

private theorem hasDerivAt_expJet {g : ℝ → Jet} {t : ℝ} {d : Jet}
    (hg : HasDerivAt g d t) : HasDerivAt (fun s => expJet (g s)) (jetMul d (expJet (g t))) t := by
  let fst := ContinuousLinearMap.fst ℝ ℂ (ℂ × ℂ)
  let snd := ContinuousLinearMap.snd ℝ ℂ (ℂ × ℂ)
  have h₀ : HasDerivAt (fun s => (g s).1) d.1 t := fst.hasFDerivAt.comp_hasDerivAt t hg
  have h₁ : HasDerivAt (fun s => (g s).2.1) d.2.1 t :=
    ((ContinuousLinearMap.fst ℝ ℂ ℂ).comp snd).hasFDerivAt.comp_hasDerivAt t hg
  have h₂ : HasDerivAt (fun s => (g s).2.2) d.2.2 t :=
    ((ContinuousLinearMap.snd ℝ ℂ ℂ).comp snd).hasFDerivAt.comp_hasDerivAt t hg
  have h₀e := h₀.cexp
  have h₁e := h₀e.mul h₁
  have h₂e := h₀e.mul (HasDerivAt.add h₂ (h₁.pow 2))
  convert h₀e.prodMk (h₁e.prodMk h₂e) using 1
  · rfl
  · ext <;> simp [jetMul, expJet] <;> ring

private theorem absolutelyContinuous_comp_contDiff {X Y : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [ProperSpace X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {a b : ℝ} {v : ℝ → X} {f : X → Y}
    (hv : AbsolutelyContinuousOnInterval v a b) (hf : ContDiff ℝ 1 f) :
    AbsolutelyContinuousOnInterval (fun t => f (v t)) a b := by
  obtain ⟨R, hR⟩ := hv.exists_bound
  have hv_mem (t : ℝ) (ht : t ∈ uIcc a b) : v t ∈ Metric.closedBall (0 : X) R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hR t ht
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : X) R).exists_bound_of_continuousOn
    (hf.continuous_fderiv (by norm_num)).continuousOn
  let D : ℝ≥0 := ⟨max C 1, (zero_le_one : (0 : ℝ) ≤ 1).trans (le_max_right _ _)⟩
  have hD : 0 < (D : ℝ) := zero_lt_one.trans_le (le_max_right _ _)
  have hLip : LipschitzOnWith D f (Metric.closedBall (0 : X) R) :=
    (convex_closedBall (0 : X) R).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ => hf.differentiable (by norm_num) x) (fun x hx => (hC x hx).trans (le_max_left _ _))
  rw [absolutelyContinuousOnInterval_iff] at hv ⊢
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := hv (ε / (D : ℝ)) (div_pos hε hD)
  refine ⟨δ, hδ, fun E hE hlen => ?_⟩
  calc
    _ ≤ ∑ i ∈ Finset.range E.1, (D : ℝ) * dist (v (E.2 i).1) (v (E.2 i).2) := by
      apply Finset.sum_le_sum
      intro i hi
      have hm := (mem_ofPred_eq.mp hE).1 i hi
      exact hLip.dist_le_mul _ (hv_mem _ hm.1) _ (hv_mem _ hm.2)
    _ < ε := by
      rw [← Finset.mul_sum, mul_comm]
      exact (lt_div_iff₀ hD).mp (h E hE hlen)

/-- The test with prescribed terminal jet `φ`, obtained by the exponential of the
integrated generator. The integration runs from the terminal time to the present time. -/
noncomputable def backwardJets {R : ℝ} (A : ℝ → JetSpace R) (b : ℝ) (φ : JetSpace R) (t : ℝ) :
    JetSpace R := mulJets (expJets (∫ s in b..t, A s)) φ

@[simp]
theorem backwardJets_terminal {R : ℝ} (A : ℝ → JetSpace R) (b : ℝ) (φ : JetSpace R) :
    backwardJets A b φ b = φ := by
  ext x <;> simp [backwardJets, expJet, jetMul]

theorem continuousOn_backwardJets {R a b : ℝ} {A : ℝ → JetSpace R} (φ : JetSpace R)
    (hA : IntervalIntegrable A volume a b) :
    ContinuousOn (backwardJets A b φ) (uIcc a b) := by
  have hq := (absolutelyContinuous_integral_add hA.symm (0 : JetSpace R)).symm.continuousOn
  simp only [zero_add] at hq
  exact (boundedBilinear_mulJets R).continuous.comp_continuousOn
    ((continuous_expJets.comp_continuousOn hq).prodMk continuousOn_const)

theorem intervalIntegrable_mul_backwardJets {R a b : ℝ} {A : ℝ → JetSpace R} (φ : JetSpace R)
    (hA : IntervalIntegrable A volume a b) :
    IntervalIntegrable (fun s => mulJets (A s) (backwardJets A b φ s)) volume a b := by
  have hcont := continuousOn_backwardJets φ hA
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  obtain ⟨C, hC, hbound⟩ := (boundedBilinear_mulJets R).bound
  rw [intervalIntegrable_iff] at hA ⊢
  have hW := (hcont.mono uIoc_subset_uIcc).aestronglyMeasurable (μ := volume) measurableSet_uIoc
  refine (hA.norm.const_mul (C * M)).mono' ((boundedBilinear_mulJets R).continuous.comp_aestronglyMeasurable
    (hA.aestronglyMeasurable.prodMk hW)) ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
  exact (hbound _ _).trans (calc
    C * ‖A t‖ * ‖backwardJets A b φ t‖ ≤ (C * ‖A t‖) * M :=
      mul_le_mul_of_nonneg_left (hM t (uIoc_subset_uIcc ht)) (mul_nonneg hC.le (norm_nonneg _))
    _ = C * M * ‖A t‖ := by ring)

private noncomputable def backwardJetValue (A : ℝ → Jet) (b : ℝ) (φ : Jet) (t : ℝ) : Jet :=
  jetMul (expJet (∫ s in b..t, A s)) φ

private theorem backwardJetValue_ac {a b : ℝ} {A : ℝ → Jet} (φ : Jet)
    (hA : IntervalIntegrable A volume a b) :
    AbsolutelyContinuousOnInterval (backwardJetValue A b φ) a b := by
  let q := fun t => ∫ s in b..t, A s
  have hq_ac : AbsolutelyContinuousOnInterval q a b := by
    simpa only [q, zero_add] using (absolutelyContinuous_integral_add hA.symm (0 : Jet)).symm
  let T : Jet →L[ℝ] Jet := jetMul_constCLM φ
  have hF : ContDiff ℝ 1 (fun p : Jet => T (expJet p)) := T.contDiff.comp contDiff_expJet
  change AbsolutelyContinuousOnInterval (fun t => T (expJet (q t))) a b
  exact absolutelyContinuous_comp_contDiff (X := Jet) (Y := Jet) (v := q)
    (f := fun p => T (expJet p)) hq_ac hF

private theorem backwardJetValue_deriv_ae {a b : ℝ} {A : ℝ → Jet} (φ : Jet)
    (hA : IntervalIntegrable A volume a b) : ∀ᵐ x : ℝ, x ∈ uIcc a b →
    HasDerivAt (backwardJetValue A b φ) (jetMul (A x) (backwardJetValue A b φ x)) x := by
  let q : ℝ → Jet := fun t => ∫ s in b..t, A s
  let T : Jet →L[ℝ] Jet := jetMul_constCLM φ
  filter_upwards [hA.ae_hasDerivAt_integral] with x hx hxmem
  have hq' : HasDerivAt q (A x) x := hx hxmem b right_mem_uIcc
  have hd : HasDerivAt (fun t => T (expJet (q t))) (T (jetMul (A x) (expJet (q x)))) x :=
    T.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_expJet hq')
  change HasDerivAt (fun t => T (expJet (q t))) (jetMul (A x) (jetMul (expJet (q x)) φ)) x
  apply hd.congr_deriv
  change jetMul (jetMul (A x) (expJet (q x))) φ = _
  exact jetMul_assoc (A x) (expJet (q x)) φ

private theorem backwardJetValue_integral_eq {a b : ℝ} {A : ℝ → Jet} (φ : Jet)
    (hA : IntervalIntegrable A volume a b)
    (hW : IntervalIntegrable (fun s => jetMul (A s) (backwardJetValue A b φ s)) volume a b) :
    ∀ t ∈ uIcc a b, backwardJetValue A b φ t = backwardJetValue A b φ a +
      ∫ s in a..t, jetMul (A s) (backwardJetValue A b φ s) :=
  eq_add_integral_of_absolutelyContinuous (X := Jet) hW (backwardJetValue_ac φ hA)
    (backwardJetValue_deriv_ae φ hA)

private theorem backwardJets_evaluation_eq {R a b : ℝ} {A : ℝ → JetSpace R} (φ : JetSpace R)
    (hA : IntervalIntegrable A volume a b) (k : Icc (-R) R) {t : ℝ} (ht : t ∈ uIcc a b) :
    backwardJets A b φ t k = backwardJetValue (fun s => A s k) b (φ k) t := by
  have hi : IntervalIntegrable A volume b t := hA.symm.mono_set'
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc (uIcc_comm a b ▸ ht)))
  change jetMul (expJet ((∫ s in b..t, A s) k)) (φ k) =
    jetMul (expJet (∫ s in b..t, A s k)) (φ k)
  exact congrArg (fun q => jetMul (expJet q) (φ k))
    (((ContinuousMap.evalCLM ℝ k : JetSpace R →L[ℝ] Jet).intervalIntegral_comp_comm hi).symm)

theorem backwardJets_integral_eq {R a b : ℝ} {A : ℝ → JetSpace R} (φ : JetSpace R)
    (hA : IntervalIntegrable A volume a b) : ∀ t ∈ uIcc a b,
    backwardJets A b φ t = backwardJets A b φ a +
      ∫ s in a..t, mulJets (A s) (backwardJets A b φ s) := by
  let G := fun s => mulJets (A s) (backwardJets A b φ s)
  have hG : IntervalIntegrable G volume a b := intervalIntegrable_mul_backwardJets φ hA
  intro t ht
  apply ContinuousMap.ext
  intro k
  let e : JetSpace R →L[ℝ] Jet := ContinuousMap.evalCLM ℝ k
  let B := fun s => A s k
  let W := backwardJetValue B b (φ k)
  have hB : IntervalIntegrable B volume a b := intervalIntegrable_iff.mpr (e.integrable_comp hA.def')
  have hGe : IntervalIntegrable (fun s => G s k) volume a b :=
    intervalIntegrable_iff.mpr (e.integrable_comp hG.def')
  have heq (s : ℝ) (hs : s ∈ uIcc a b) : jetMul (B s) (W s) = G s k :=
    congrArg (jetMul (B s)) (backwardJets_evaluation_eq φ hA k hs).symm
  have hW : IntervalIntegrable (fun s => jetMul (B s) (W s)) volume a b :=
    hGe.congr (fun s hs => (heq s (uIoc_subset_uIcc hs)).symm)
  have hresult := backwardJetValue_integral_eq (φ k) hB hW t ht
  have hi : IntervalIntegrable G volume a t := hG.mono_set'
    (uIoc_subset_uIoc_of_uIcc_subset_uIcc (uIcc_subset_uIcc left_mem_uIcc ht))
  have hchange : (∫ s in a..t, jetMul (B s) (W s)) = ∫ s in a..t, G s k :=
    intervalIntegral.integral_congr fun s hs => heq s (uIcc_subset_uIcc left_mem_uIcc ht hs)
  have hEval : e (∫ s in a..t, G s) = ∫ s in a..t, G s k :=
    (e.intervalIntegral_comp_comm hi).symm
  rw [hchange, ← hEval] at hresult
  change backwardJets A b φ t k = backwardJets A b φ a k + e (∫ s in a..t, G s)
  rw [backwardJets_evaluation_eq φ hA k ht, backwardJets_evaluation_eq φ hA k left_mem_uIcc]
  exact hresult

end DropFormation.Manuscript.AppD.Lemma01WeakJets
