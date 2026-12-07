import DropFormation.Definitions.LittleHolderComplete
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Tactic.Linarith

/-!
# Axial derivatives from translated initial data

The parameterized path is differentiable in the continuous-time little
Hölder norm. Evaluation at a time and an axial point commutes with the
parameter derivatives. The translation identity identifies each evaluated
derivative with an axial derivative of the graph.
-/

namespace DropFormation.Manuscript.S07.Prop01TranslatedDataJets

open Filter Set
open scoped ContDiff Topology

private noncomputable def evalLift (L : ℝ) (k : ℕ) (α z : ℝ) : LittleHolder L k α →L[ℝ] ℝ where
  toFun f := liftCircle L f z
  map_add' f g := littleHolder_add_apply f g (z : AddCircle L)
  map_smul' a f := littleHolder_smul_apply a f (z : AddCircle L)
  cont := (lipschitzWith_holderProfile_eval (k := k) (α := α) (z : AddCircle L)).continuous.comp
    continuous_subtype_val

private noncomputable def evalPath (L : ℝ) (k : ℕ) (α T : ℝ) (t : Icc (0 : ℝ) T) (z : ℝ) :
    C(Icc (0 : ℝ) T, LittleHolder L k α) →L[ℝ] ℝ :=
  (evalLift L k α z).comp (ContinuousMap.evalCLM ℝ (M := LittleHolder L k α) t)

/-- The differentiated path represents one axial derivative simultaneously
at all times of the closed interval. -/
theorem iteratedDeriv_translatedData_eval {L α T : ℝ} {j k : ℕ}
    {h : ℝ → AddCircle L → ℝ} {F : ℝ → C(Icc (0 : ℝ) T, LittleHolder L k α)}
    (hF : ContDiffAt ℝ (j : ℕ∞ω) F 0)
    (hTranslate : ∀ (t : Icc (0 : ℝ) T) (z : ℝ),
      (fun s ↦ liftCircle L (F s t) z) =ᶠ[𝓝 (0 : ℝ)]
        (fun s ↦ liftCircle L (h t) (z + s)))
    (t : Icc (0 : ℝ) T) (z : ℝ) :
    liftCircle L (iteratedDeriv j F 0 t) z = iteratedDeriv j (liftCircle L (h t)) z := by
  let ev := evalPath L k α T t z
  have hEval : ev (iteratedDeriv j F 0) = iteratedDeriv j (ev ∘ F) 0 := by
    simp only [iteratedDeriv_eq_iteratedFDeriv, ev.iteratedFDeriv_comp_left hF (i := j) le_rfl,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  have hEq : (ev ∘ F) =ᶠ[𝓝 (0 : ℝ)] (fun s ↦ liftCircle L (h t) (z + s)) :=
    hTranslate t z
  change ev (iteratedDeriv j F 0) = _
  rw [hEval, Filter.EventuallyEq.iteratedDeriv_eq j hEq]
  simp only [iteratedDeriv_comp_const_add, add_zero]

/-- Point evaluation and the translation germ give genuine spatial
regularity through the order available in the parameter. -/
theorem contDiff_lift_of_translatedData {L α T : ℝ} {j k : ℕ}
    {h : ℝ → AddCircle L → ℝ} {F : ℝ → C(Icc (0 : ℝ) T, LittleHolder L k α)}
    (hF : ContDiffAt ℝ (j : ℕ∞ω) F 0)
    (hTranslate : ∀ (t : Icc (0 : ℝ) T) (z : ℝ),
      (fun s ↦ liftCircle L (F s t) z) =ᶠ[𝓝 (0 : ℝ)]
        (fun s ↦ liftCircle L (h t) (z + s)))
    (t : Icc (0 : ℝ) T) : ContDiff ℝ (j : ℕ∞ω) (liftCircle L (h t)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro z
  let ev := evalPath L k α T t z
  let shift (x : ℝ) : ℝ := x - z
  have hParam : ContDiffAt ℝ (j : ℕ∞ω) (fun s ↦ liftCircle L (F s t) z) 0 :=
    ContDiffAt.continuousLinearMap_comp ev hF
  have hLocal : ContDiffAt ℝ (j : ℕ∞ω) (fun s ↦ liftCircle L (h t) (z + s)) (shift z) := by
    simpa only [shift, sub_self] using hParam.congr_of_eventuallyEq (hTranslate t z).symm
  have hShift : ContDiffAt ℝ (j : ℕ∞ω) shift z := contDiffAt_id.sub contDiffAt_const
  have hComp : ((fun s ↦ liftCircle L (h t) (z + s)) ∘ shift) = liftCircle L (h t) := by
    funext x
    change liftCircle L (h t) (z + (x - z)) = liftCircle L (h t) x
    rw [show z + (x - z) = x by abel]
  rw [← hComp]
  exact hLocal.comp z hShift

private theorem iteratedDeriv_comp_order (j i : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv i (iteratedDeriv j f) = iteratedDeriv (j + i) f := by
  simp only [iteratedDeriv_eq_iterate, Nat.add_comm j i, Function.iterate_add, Function.comp_apply]

/-- A parameter jet valued in little Hölder order `k) yields ordinary
spatial regularity through order `j + k`. -/
theorem contDiff_lift_add_order_of_translatedData {L α T : ℝ} {j k : ℕ}
    {h : ℝ → AddCircle L → ℝ} {F : ℝ → C(Icc (0 : ℝ) T, LittleHolder L k α)}
    (hF : ContDiffAt ℝ (j : ℕ∞ω) F 0)
    (hTranslate : ∀ (t : Icc (0 : ℝ) T) (z : ℝ),
      (fun s ↦ liftCircle L (F s t) z) =ᶠ[𝓝 (0 : ℝ)]
        (fun s ↦ liftCircle L (h t) (z + s)))
    (t : Icc (0 : ℝ) T) : ContDiff ℝ ((j + k : ℕ) : ℕ∞ω) (liftCircle L (h t)) := by
  have hBase := contDiff_nat_iff_iteratedDeriv.mp (contDiff_lift_of_translatedData hF hTranslate t)
  have hJetEq := funext (iteratedDeriv_translatedData_eval hF hTranslate t)
  have hJet : ContDiff ℝ k (iteratedDeriv j (liftCircle L (h t))) := by
    rw [← hJetEq]
    exact (iteratedDeriv j F 0 t).val.property.1
  have hTop := contDiff_nat_iff_iteratedDeriv.mp hJet
  refine contDiff_nat_iff_iteratedDeriv.mpr ⟨?_, ?_⟩
  · intro m hm
    by_cases hmj : m ≤ j
    · exact hBase.1 m hmj
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ m by omega)
      rw [← iteratedDeriv_comp_order]
      exact hTop.1 i (by omega)
  · intro m hm
    by_cases hmj : m < j
    · exact hBase.2 m hmj
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (show j ≤ m by omega)
      rw [← iteratedDeriv_comp_order]
      exact hTop.2 i (by omega)

/-- Jets vary continuously with both a little Hölder path and the point of
evaluation. The Hölder distance controls the change in the path uniformly
in the point of evaluation. -/
theorem continuous_circleJet_of_continuous_path {X : Type*} [TopologicalSpace X]
    {L α : ℝ} {k i : ℕ} {W : X → LittleHolder L k α} (hW : Continuous W) (hi : i ≤ k) :
    Continuous (fun tz : X × ℝ ↦ circleJet L i (W tz.1) tz.2) := by
  apply continuous_iff_continuousAt.mpr
  intro p
  refine Metric.continuousAt_iff'.mpr ?_
  intro ε hε
  have hPath : ContinuousAt (fun tz : X × ℝ ↦ W tz.1) p :=
    (hW.comp continuous_fst).continuousAt
  have hSpace : Continuous (fun z : ℝ ↦ circleJet L i (W p.1) z) :=
    ((W p.1).val.property.1.of_le (by exact_mod_cast hi)).continuous_iteratedDeriv' i
  have hPoint : ContinuousAt (fun tz : X × ℝ ↦ circleJet L i (W p.1) tz.2) p :=
    (hSpace.comp continuous_snd).continuousAt
  filter_upwards [Metric.continuousAt_iff'.mp hPath (ε / 2) (half_pos hε),
    Metric.continuousAt_iff'.mp hPoint (ε / 2) (half_pos hε)] with q hqPath hqPoint
  have hJet :
      dist (circleJet L i (W q.1) q.2) (circleJet L i (W p.1) q.2) ≤ dist (W q.1) (W p.1) :=
    dist_circleJet_le_dist_holderProfile hi (W q.1).val (W p.1).val q.2
  calc
    dist (circleJet L i (W q.1) q.2) (circleJet L i (W p.1) p.2) ≤
        dist (circleJet L i (W q.1) q.2) (circleJet L i (W p.1) q.2) +
          dist (circleJet L i (W p.1) q.2) (circleJet L i (W p.1) p.2) :=
      dist_triangle _ _ _
    _ ≤ dist (W q.1) (W p.1) + dist (circleJet L i (W p.1) q.2) (circleJet L i (W p.1) p.2) :=
      add_le_add hJet le_rfl
    _ < ε := by linarith

/-- The differentiated path gives joint continuity of each of its spatial
jets through the initial and terminal times of the compact time interval. -/
theorem continuous_axial_jets_of_translatedData {L α T : ℝ} {j k i : ℕ}
    {h : ℝ → AddCircle L → ℝ} {F : ℝ → C(Icc (0 : ℝ) T, LittleHolder L k α)}
    (hF : ContDiffAt ℝ (j : ℕ∞ω) F 0)
    (hTranslate : ∀ (t : Icc (0 : ℝ) T) (z : ℝ),
      (fun s ↦ liftCircle L (F s t) z) =ᶠ[𝓝 (0 : ℝ)]
        (fun s ↦ liftCircle L (h t) (z + s)))
    (hi : i ≤ k) :
    Continuous (fun tz : Icc (0 : ℝ) T × ℝ ↦ iteratedDeriv (j + i) (liftCircle L (h tz.1)) tz.2) := by
  let W : C(Icc (0 : ℝ) T, LittleHolder L k α) := iteratedDeriv j F 0
  have hJet (t : Icc (0 : ℝ) T) : liftCircle L (W t) = iteratedDeriv j (liftCircle L (h t)) :=
    funext (iteratedDeriv_translatedData_eval hF hTranslate t)
  have hEq :
      (fun tz : Icc (0 : ℝ) T × ℝ ↦ circleJet L i (W tz.1) tz.2) =
        (fun tz ↦ iteratedDeriv (j + i) (liftCircle L (h tz.1)) tz.2) := by
    funext tz
    rw [circleJet, hJet, iteratedDeriv_comp_order]
  rw [← hEq]
  exact continuous_circleJet_of_continuous_path W.continuous hi

end DropFormation.Manuscript.S07.Prop01TranslatedDataJets
