import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Compact
import DropFormation.Definitions.Evolution
import DropFormation.Manuscript.S07.Lemma02Statement
import DropFormation.Manuscript.S07.Lemma03Statement
import DropFormation.Manuscript.S07.Prop01Contraction
import DropFormation.Manuscript.S07.Prop01ContinuationUniqueness
import DropFormation.Manuscript.S07.Prop01PathAnalytic

/-!
# Linear evolution operators and fixed-point bridge for Proposition 7.1

Packages the uniform well-posedness estimate from `Lemma03Statement` into continuous
linear operators `linInit` and `linForce` on `C(Icc 0 T, LittleHolder L k ν)` with
bounds independent of `T ∈ [0, Tmax]`, proves the small-time decay of `linForce` on
constant forcing paths, and establishes the equivalence between fixed points of the
Duhamel/linear-evolution map and `IsPositiveStokesEvolution`.
-/

noncomputable section

open scoped Topology

namespace DropFormation.Manuscript.S07.Prop01LinearOperators

/-- Pointwise evaluation of a `LittleHolder` lift as a norm-1 continuous linear map. -/
def evalLiftCLM (L : ℝ) (k : ℕ) (α z : ℝ) : LittleHolder L k α →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun f => liftCircle L (fun w => f w) z
      map_add' := fun f g => by simp [liftCircle]
      map_smul' := fun c f => by simp [liftCircle] }
    1
    (fun f => by
      rw [one_mul]
      have hlip := lipschitzWith_holderProfile_eval (L := L) (k := k) (α := α) (z : AddCircle L)
      have hdist := hlip.dist_le_mul f.val 0
      change |f (z : AddCircle L) - 0| ≤ 1 * dist f.val 0 at hdist
      rw [one_mul, sub_zero, dist_zero_right] at hdist
      change |f (z : AddCircle L)| ≤ ‖f‖ at hdist
      simpa [liftCircle] using hdist)

@[simp]
theorem evalLiftCLM_apply (L : ℝ) (k : ℕ) (α z : ℝ) (f : LittleHolder L k α) :
    evalLiftCLM L k α z f = liftCircle L (fun w => f w) z := rfl

theorem littleHolder_ext {L : ℝ} {k : ℕ} {α : ℝ} {f g : LittleHolder L k α}
    (h : ∀ z : AddCircle L, f z = g z) : f = g :=
  Subtype.ext (Subtype.ext (funext h))

theorem littleHolder_ext_lift {L : ℝ} {k : ℕ} {α : ℝ} {f g : LittleHolder L k α}
    (h : ∀ z : ℝ, liftCircle L (fun w => f w) z = liftCircle L (fun w => g w) z) : f = g := by
  refine littleHolder_ext fun z => ?_
  refine Quotient.inductionOn z fun x => ?_
  simpa [liftCircle] using h x

/-- Linear well-posedness data for a fixed linearized operator `A` up to horizon `Tmax`. -/
structure LinearSolverData {L ν : ℝ} [Fact (0 < L)] (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν) (Tmax : ℝ) where
  C : ℝ
  hC : 0 < C
  solve : ∀ {T : ℝ} (hT : 0 ≤ T), T ≤ Tmax →
    ∀ (x : LittleHolder L 3 ν) (f : C(Set.Icc 0 T, LittleHolder L 2 ν)),
      ∃ v, Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A x f v ∧
        (∀ w, Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A x f w → w = v) ∧
        ‖v‖ + ‖A.compLeftContinuous ℝ (Set.Icc 0 T) v + f‖ ≤ C * (‖x‖ + ‖f‖)

/-- Extract `LinearSolverData` from `Lemma03Statement.statement`. -/
def LinearSolverData.of_lemma03
    {L η γ ν : ℝ} [Fact (0 < L)] (hη : 0 < η) (hγ : 0 < γ) (hν₀ : 0 < ν) (hν₁ : ν < 1)
    (hL3 : Lemma03Statement.statement)
    {G' : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG' : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G')
    {h₀ : LittleHolder L 3 ν} (hh₀ : ∀ z, 0 < h₀ z)
    {q₀ : ℝ} (hq₀ : 0 < q₀) (b₀ : ℝ) {Tmax : ℝ} (hTmax : 0 < Tmax) :
    LinearSolverData hν₀ hν₁
      (q₀ • fderiv ℝ G' h₀ + b₀ • Prop01AxialDerivative.axialDerivative) Tmax :=
  let hspec := Classical.choose_spec (hL3 L η γ hη hγ ν hν₀ hν₁)
  let hCex := hspec.2 G' hG' h₀ hh₀ q₀ hq₀ b₀ Tmax hTmax
  { C := Classical.choose hCex
    hC := (Classical.choose_spec hCex).1
    solve := (Classical.choose_spec hCex).2 }

section LinearOps

variable {L ν : ℝ} [Fact (0 < L)] {hν₀ : 0 < ν} {hν₁ : ν < 1}
variable {A : LittleHolder L 3 ν →L[ℝ] LittleHolder L 2 ν} {Tmax : ℝ}

private theorem isLinearEvolution_zero
    {T : ℝ} (hT : 0 ≤ T) :
    Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A (0 : LittleHolder L 3 ν)
      (0 : C(Set.Icc 0 T, LittleHolder L 2 ν)) 0 := by
  refine ⟨rfl, fun t => ?_⟩
  have hconst : (fun r : ℝ =>
      Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
        (Set.IccExtend hT (⇑(0 : C(Set.Icc 0 T, LittleHolder L 3 ν))) r)) =
      fun _ => 0 := by
    ext r
    refine littleHolder_ext fun z => ?_
    simp [Set.IccExtend]
  rw [hconst]
  have hd := hasDerivWithinAt_const (t : ℝ) (Set.Icc 0 T) (0 : LittleHolder L 2 ν)
  convert hd using 1
  simp

private theorem isLinearEvolution_add
    {T : ℝ} (hT : 0 ≤ T)
    {x₁ x₂ : LittleHolder L 3 ν} {f₁ f₂ : C(Set.Icc 0 T, LittleHolder L 2 ν)}
    {v₁ v₂ : C(Set.Icc 0 T, LittleHolder L 3 ν)}
    (hv₁ : Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A x₁ f₁ v₁)
    (hv₂ : Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A x₂ f₂ v₂) :
    Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A (x₁ + x₂) (f₁ + f₂) (v₁ + v₂) := by
  refine ⟨?_, fun t => ?_⟩
  · simp [hv₁.1, hv₂.1]
  · have hsum_pt : ∀ r : ℝ,
        Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
          (Set.IccExtend hT (⇑v₁) r) +
        Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
          (Set.IccExtend hT (⇑v₂) r) =
        Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
          (Set.IccExtend hT (⇑(v₁ + v₂)) r) := fun r => by
      refine littleHolder_ext fun z => ?_
      change v₁ (Set.projIcc 0 T hT r) z + v₂ (Set.projIcc 0 T hT r) z =
        (v₁ (Set.projIcc 0 T hT r) + v₂ (Set.projIcc 0 T hT r)) z
      rfl
    have hd := ((hv₁.2 t).add (hv₂.2 t)).congr (fun r _ => (hsum_pt r).symm) (hsum_pt t).symm
    refine hd.congr_deriv ?_
    change A (v₁ t) + f₁ t + (A (v₂ t) + f₂ t) = A (v₁ t + v₂ t) + (f₁ t + f₂ t)
    rw [map_add]
    abel

private theorem isLinearEvolution_smul
    {T : ℝ} (hT : 0 ≤ T) (c : ℝ)
    {x : LittleHolder L 3 ν} {f : C(Set.Icc 0 T, LittleHolder L 2 ν)}
    {v : C(Set.Icc 0 T, LittleHolder L 3 ν)}
    (hv : Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A x f v) :
    Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A (c • x) (c • f) (c • v) := by
  refine ⟨?_, fun t => ?_⟩
  · simp [hv.1]
  · have hsm_pt : ∀ r : ℝ,
        c • Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
          (Set.IccExtend hT (⇑v) r) =
        Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
          (Set.IccExtend hT (⇑(c • v)) r) := fun r => by
      refine littleHolder_ext fun z => ?_
      change c * v (Set.projIcc 0 T hT r) z = (c • v (Set.projIcc 0 T hT r)) z
      rfl
    have hd := ((hv.2 t).const_smul c).congr (fun r _ => (hsm_pt r).symm) (hsm_pt t).symm
    refine hd.congr_deriv ?_
    change c • (A (v t) + f t) = A (c • v t) + c • f t
    rw [map_smul, smul_add]

/-- The raw unique solution of `IsLinearEvolution` for `(x, f)`. -/
def linSolve (S : LinearSolverData hν₀ hν₁ A Tmax) {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax)
    (x : LittleHolder L 3 ν) (f : C(Set.Icc 0 T, LittleHolder L 2 ν)) :
    C(Set.Icc 0 T, LittleHolder L 3 ν) :=
  Classical.choose (S.solve hT hTmax x f)

theorem linSolve_isLinear (S : LinearSolverData hν₀ hν₁ A Tmax)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax)
    (x : LittleHolder L 3 ν) (f : C(Set.Icc 0 T, LittleHolder L 2 ν)) :
    Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A x f (linSolve S hT hTmax x f) :=
  (Classical.choose_spec (S.solve hT hTmax x f)).1

theorem linSolve_unique (S : LinearSolverData hν₀ hν₁ A Tmax)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax)
    {x : LittleHolder L 3 ν} {f : C(Set.Icc 0 T, LittleHolder L 2 ν)}
    {w : C(Set.Icc 0 T, LittleHolder L 3 ν)}
    (hw : Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A x f w) :
    w = linSolve S hT hTmax x f :=
  (Classical.choose_spec (S.solve hT hTmax x f)).2.1 w hw

theorem norm_linSolve_le (S : LinearSolverData hν₀ hν₁ A Tmax)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax)
    (x : LittleHolder L 3 ν) (f : C(Set.Icc 0 T, LittleHolder L 2 ν)) :
    ‖linSolve S hT hTmax x f‖ ≤ S.C * (‖x‖ + ‖f‖) := by
  have h := (Classical.choose_spec (S.solve hT hTmax x f)).2.2
  change ‖linSolve S hT hTmax x f‖ +
    ‖A.compLeftContinuous ℝ (Set.Icc 0 T) (linSolve S hT hTmax x f) + f‖ ≤ S.C * (‖x‖ + ‖f‖) at h
  linarith [norm_nonneg (A.compLeftContinuous ℝ (Set.Icc 0 T) (linSolve S hT hTmax x f) + f)]

/-- Continuous linear map taking initial data `x` to the homogeneous solution (`f = 0`). -/
def linInit (S : LinearSolverData hν₀ hν₁ A Tmax)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax) :
    LittleHolder L 3 ν →L[ℝ] C(Set.Icc 0 T, LittleHolder L 3 ν) :=
  LinearMap.mkContinuous
    { toFun := fun x => linSolve S hT hTmax x 0
      map_add' := fun x₁ x₂ => by
        symm
        refine linSolve_unique S hT hTmax ?_
        simpa using isLinearEvolution_add hT
          (linSolve_isLinear S hT hTmax x₁ 0) (linSolve_isLinear S hT hTmax x₂ 0)
      map_smul' := fun c x => by
        symm
        refine linSolve_unique S hT hTmax ?_
        simpa using isLinearEvolution_smul hT c (linSolve_isLinear S hT hTmax x 0) }
    S.C
    (fun x => by
      simpa using norm_linSolve_le S hT hTmax x 0)

/-- Continuous linear map taking forcing `f` to the zero-initial-data solution (`x = 0`). -/
def linForce (S : LinearSolverData hν₀ hν₁ A Tmax)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax) :
    C(Set.Icc 0 T, LittleHolder L 2 ν) →L[ℝ] C(Set.Icc 0 T, LittleHolder L 3 ν) :=
  LinearMap.mkContinuous
    { toFun := fun f => linSolve S hT hTmax 0 f
      map_add' := fun f₁ f₂ => by
        symm
        refine linSolve_unique S hT hTmax ?_
        simpa using isLinearEvolution_add hT
          (linSolve_isLinear S hT hTmax 0 f₁) (linSolve_isLinear S hT hTmax 0 f₂)
      map_smul' := fun c f => by
        symm
        refine linSolve_unique S hT hTmax ?_
        simpa using isLinearEvolution_smul hT c (linSolve_isLinear S hT hTmax 0 f) }
    S.C
    (fun f => by
      simpa using norm_linSolve_le S hT hTmax 0 f)

theorem norm_linInit_le (S : LinearSolverData hν₀ hν₁ A Tmax)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax) :
    ‖linInit S hT hTmax‖ ≤ S.C :=
  LinearMap.mkContinuous_norm_le _ S.hC.le _

theorem norm_linForce_le (S : LinearSolverData hν₀ hν₁ A Tmax)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax) :
    ‖linForce S hT hTmax‖ ≤ S.C :=
  LinearMap.mkContinuous_norm_le _ S.hC.le _

theorem linSolve_eq_add (S : LinearSolverData hν₀ hν₁ A Tmax)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax)
    (x : LittleHolder L 3 ν) (f : C(Set.Icc 0 T, LittleHolder L 2 ν)) :
    linSolve S hT hTmax x f = linInit S hT hTmax x + linForce S hT hTmax f := by
  symm
  refine linSolve_unique S hT hTmax ?_
  have hadd := isLinearEvolution_add hT
    (linSolve_isLinear S hT hTmax x 0) (linSolve_isLinear S hT hTmax 0 f)
  rw [add_zero, zero_add] at hadd
  exact hadd

theorem fixedPoint_iff_isLinearEvolution (S : LinearSolverData hν₀ hν₁ A Tmax)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax)
    {x : LittleHolder L 3 ν} {f : C(Set.Icc 0 T, LittleHolder L 2 ν)}
    {v : C(Set.Icc 0 T, LittleHolder L 3 ν)} :
    v = linInit S hT hTmax x + linForce S hT hTmax f ↔
      Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A x f v := by
  rw [← linSolve_eq_add S hT hTmax x f]
  constructor
  · intro hv
    rw [hv]
    exact linSolve_isLinear S hT hTmax x f
  · intro hv
    exact linSolve_unique S hT hTmax hv

theorem const_eq_linInit_sub_linForce (S : LinearSolverData hν₀ hν₁ A Tmax)
    {T : ℝ} (hT : 0 ≤ T) (hTmax : T ≤ Tmax) (h₀ : LittleHolder L 3 ν) :
    ContinuousMap.const (Set.Icc 0 T) h₀ =
      linInit S hT hTmax h₀ - linForce S hT hTmax (ContinuousMap.const (Set.Icc 0 T) (A h₀)) := by
  have heq : ContinuousMap.const (Set.Icc 0 T) h₀ =
      linInit S hT hTmax h₀ + linForce S hT hTmax (ContinuousMap.const (Set.Icc 0 T) (-A h₀)) := by
    rw [fixedPoint_iff_isLinearEvolution]
    refine ⟨rfl, fun t => ?_⟩
    have hconst : (fun r : ℝ =>
        Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
          (Set.IccExtend hT (⇑(ContinuousMap.const (Set.Icc 0 T) h₀)) r)) =
        fun _ => Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le h₀ := by
      ext r
      refine littleHolder_ext fun z => ?_
      change (ContinuousMap.const (Set.Icc 0 T) h₀ (Set.projIcc 0 T hT r)) z = h₀ z
      rfl
    rw [hconst]
    have hd := hasDerivWithinAt_const (t : ℝ) (Set.Icc 0 T)
      (Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le h₀)
    simpa [add_neg_cancel] using hd
  rw [heq, sub_eq_add_neg]
  congr 1
  have hneg : ContinuousMap.const (Set.Icc 0 T) (-A h₀) =
      -(ContinuousMap.const (Set.Icc 0 T) (A h₀)) := by
    ext t
    simp
  rw [hneg, map_neg]

theorem norm_linForce_const_lt (S : LinearSolverData hν₀ hν₁ A Tmax)
    (hTmax : 0 < Tmax) (g₀ : LittleHolder L 2 ν) {ε : ℝ} (hε : 0 < ε) :
    ∃ T₁ > 0, ∃ hT₁ : T₁ ≤ Tmax,
      ∀ {T : ℝ} (hT : 0 ≤ T) (hTT₁ : T ≤ T₁),
        ‖linForce S hT (hTT₁.trans hT₁) (ContinuousMap.const (Set.Icc 0 T) g₀)‖ < ε := by
  have hC : 0 < S.C := S.hC
  let δ := ε / (2 * S.C)
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨gS, hgS⟩ := Prop01PathAnalytic.exists_smooth_approx_littleHolder
    (Fact.out : 0 < L) hν₀.le hν₁.le g₀ hδ
  let gS₂ := Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le gS
  let denom := S.C * ‖A gS‖ + ‖gS‖ + 1
  have hdenom : 0 < denom := by positivity
  let T₁ := min Tmax (ε / (2 * denom))
  have hT₁_pos : 0 < T₁ := lt_min hTmax (div_pos hε (by positivity))
  have hT₁_le : T₁ ≤ Tmax := min_le_left _ _
  refine ⟨T₁, hT₁_pos, hT₁_le, fun {T} hT hTT₁ => ?_⟩
  have hTTmax : T ≤ Tmax := hTT₁.trans hT₁_le
  let zPath : C(Set.Icc 0 T, LittleHolder L 3 ν) :=
    ⟨fun t => (t : ℝ) • gS, continuous_subtype_val.smul continuous_const⟩
  let fApprox : C(Set.Icc 0 T, LittleHolder L 2 ν) :=
    ⟨fun t => gS₂ - (t : ℝ) • A gS,
      continuous_const.sub (continuous_subtype_val.smul continuous_const)⟩
  have hz_isLin : Lemma03Statement.IsLinearEvolution hT hν₀ hν₁ A 0 fApprox zPath := by
    refine ⟨?_, fun t => ?_⟩
    · simp [zPath]
    · have hfn : (fun r : ℝ =>
          Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
            (Set.IccExtend hT (⇑zPath) r)) =
          fun r : ℝ => (Set.projIcc 0 T hT r : ℝ) • gS₂ := by
        ext r
        refine littleHolder_ext fun z => ?_
        change (zPath (Set.projIcc 0 T hT r)) z = ((Set.projIcc 0 T hT r : ℝ) • gS₂) z
        simp [zPath, gS₂]
      rw [hfn]
      have hproj : HasDerivWithinAt (fun r : ℝ => (Set.projIcc 0 T hT r : ℝ)) 1 (Set.Icc 0 T) t := by
        refine (hasDerivWithinAt_id (t : ℝ) (Set.Icc 0 T)).congr ?_ ?_
        · intro r hr
          exact congrArg Subtype.val (Set.projIcc_of_mem hT hr)
        · exact congrArg Subtype.val (Set.projIcc_of_mem hT t.property)
      have hd := hproj.smul_const gS₂
      rw [one_smul] at hd
      convert hd using 1
      change A ((t : ℝ) • gS) + (gS₂ - (t : ℝ) • A gS) = gS₂
      rw [map_smul]
      abel
  let Lf := linForce S hT hTTmax
  let c0 : C(Set.Icc 0 T, LittleHolder L 2 ν) := ContinuousMap.const (Set.Icc 0 T) g₀
  let c2 : C(Set.Icc 0 T, LittleHolder L 2 ν) := ContinuousMap.const (Set.Icc 0 T) gS₂
  have hconst_split : c0 = (c0 - c2) + (c2 - fApprox) + fApprox := by abel
  have hz_eq : zPath = Lf fApprox := by
    have hz_solve := linSolve_unique S hT hTTmax hz_isLin
    rw [linSolve_eq_add S hT hTTmax 0 fApprox, map_zero, zero_add] at hz_solve
    exact hz_solve
  have hz_norm : ‖zPath‖ ≤ T * ‖gS‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg gS))).2 fun t => ?_
    change ‖(t : ℝ) • gS‖ ≤ T * ‖gS‖
    rw [norm_smul, Real.norm_of_nonneg t.property.1]
    exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg gS)
  have hdiff1_norm : ‖c0 - c2‖ ≤ ‖gS₂ - g₀‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun t => ?_
    change ‖g₀ - gS₂‖ ≤ ‖gS₂ - g₀‖
    rw [norm_sub_rev]
  have hdiff2_norm : ‖c2 - fApprox‖ ≤ T * ‖A gS‖ := by
    refine (ContinuousMap.norm_le _ (mul_nonneg hT (norm_nonneg _))).2 fun t => ?_
    change ‖gS₂ - (gS₂ - (t : ℝ) • A gS)‖ ≤ T * ‖A gS‖
    rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg t.property.1]
    exact mul_le_mul_of_nonneg_right t.property.2 (norm_nonneg _)
  have hL : ‖Lf‖ ≤ S.C := norm_linForce_le S hT hTTmax
  have h1 : ‖Lf (c0 - c2)‖ < ε / 2 := by
    have ha : ‖Lf (c0 - c2)‖ ≤ S.C * ‖gS₂ - g₀‖ :=
      (Lf.le_opNorm _).trans (mul_le_mul hL hdiff1_norm (norm_nonneg _) hC.le)
    have hb : S.C * ‖gS₂ - g₀‖ < S.C * δ := mul_lt_mul_of_pos_left hgS hC
    have hc : S.C * δ = ε / 2 := by dsimp [δ]; field_simp [hC.ne']
    exact ha.trans_lt (hb.trans_eq hc)
  have h2 : ‖Lf (c2 - fApprox)‖ + ‖zPath‖ < ε / 2 := by
    have h2a : ‖Lf (c2 - fApprox)‖ ≤ S.C * (T * ‖A gS‖) :=
      (Lf.le_opNorm _).trans (mul_le_mul hL hdiff2_norm (norm_nonneg _) hC.le)
    have hT_bound : T ≤ ε / (2 * denom) := hTT₁.trans (min_le_right _ _)
    have hstrict : T * (S.C * ‖A gS‖ + ‖gS‖) < ε / 2 := by
      have ha : T * (S.C * ‖A gS‖ + ‖gS‖) ≤ (ε / (2 * denom)) * (S.C * ‖A gS‖ + ‖gS‖) :=
        mul_le_mul_of_nonneg_right hT_bound (by positivity)
      have hb : (ε / (2 * denom)) * (S.C * ‖A gS‖ + ‖gS‖) < (ε / (2 * denom)) * denom :=
        mul_lt_mul_of_pos_left (by linarith) (div_pos hε (by positivity))
      have hc : (ε / (2 * denom)) * denom = ε / 2 := by field_simp [hdenom.ne']
      exact ha.trans_lt (hb.trans_eq hc)
    have hsum_eq : S.C * (T * ‖A gS‖) + T * ‖gS‖ = T * (S.C * ‖A gS‖ + ‖gS‖) := by ring
    exact (add_le_add h2a hz_norm).trans_lt (hsum_eq ▸ hstrict)
  have htri : ‖Lf c0‖ ≤ ‖Lf (c0 - c2)‖ + (‖Lf (c2 - fApprox)‖ + ‖zPath‖) := by
    calc ‖Lf c0‖
      _ = ‖Lf (c0 - c2) + Lf (c2 - fApprox) + zPath‖ := by
          conv_lhs => rw [hconst_split, map_add, map_add, ← hz_eq]
      _ ≤ ‖Lf (c0 - c2)‖ + ‖Lf (c2 - fApprox) + zPath‖ := by
          rw [add_assoc]; exact norm_add_le _ _
      _ ≤ ‖Lf (c0 - c2)‖ + (‖Lf (c2 - fApprox)‖ + ‖zPath‖) :=
          add_le_add le_rfl (norm_add_le _ _)
  exact htri.trans_lt ((add_lt_add h1 h2).trans_eq (add_halves ε))

end LinearOps

section EvolutionBridge

variable {L η γ ν : ℝ} [Fact (0 < L)]

omit [Fact (0 < L)] in
/-- A point on the wall `r = h(z)` in the `z`-plane lies in `closure (tube h)` when `h` is positive. -/
theorem wall_mem_closure_tube {h : AddCircle L → ℝ} (hh : ∀ z : AddCircle L, 0 < h z) (z : ℝ) :
    ((!₂[liftCircle L h z, 0] : EuclideanSpace ℝ (Fin 2)), (z : AddCircle L)) ∈ closure (tube h) := by
  let pt (t : ℝ) : PeriodicSpace L := (!₂[t * liftCircle L h z, 0], (z : AddCircle L))
  have hcont_vec : Continuous (fun t : ℝ => (!₂[t * liftCircle L h z, 0] : EuclideanSpace ℝ (Fin 2))) := by
    have heq : (fun t : ℝ => (!₂[t * liftCircle L h z, 0] : EuclideanSpace ℝ (Fin 2))) =
        (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm ∘
          fun t : ℝ => ![t * liftCircle L h z, 0] := by
      ext t i
      fin_cases i <;> rfl
    rw [heq]
    refine (LinearMap.continuous_of_finiteDimensional
      (WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)).symm.toLinearMap).comp (continuous_pi fun i => ?_)
    fin_cases i
    · exact continuous_id.mul continuous_const
    · exact continuous_const
  have hcont : Continuous pt := hcont_vec.prodMk continuous_const
  have htend : Filter.Tendsto (fun n : ℕ => pt (1 - 1 / ((n : ℝ) + 2))) Filter.atTop
      (𝓝 ((!₂[liftCircle L h z, 0] : EuclideanSpace ℝ (Fin 2)), (z : AddCircle L))) := by
    have hseq : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 1) := by
      have h0 : Filter.Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n + 1 : ℕ) + 1 : ℝ))
          Filter.atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp
          (Filter.tendsto_add_atTop_nat 1))
      rw [sub_zero] at h0
      refine h0.congr fun n => ?_
      push_cast
      ring_nf
    have hlim : pt 1 = ((!₂[liftCircle L h z, 0] : EuclideanSpace ℝ (Fin 2)), (z : AddCircle L)) := by
      simp [pt]
    rw [← hlim]
    exact hcont.continuousAt.tendsto.comp hseq
  refine mem_closure_of_tendsto htend (Filter.Eventually.of_forall fun n => ?_)
  have hzpos : 0 < liftCircle L h z := hh (z : AddCircle L)
  rw [mem_tube_iff hzpos]
  change ((1 - 1 / ((n : ℝ) + 2)) * liftCircle L h z) ^ 2 + 0 ^ 2 < (liftCircle L h z) ^ 2
  rw [zero_pow two_ne_zero, add_zero, mul_pow]
  have hsq : (1 - 1 / ((n : ℝ) + 2)) ^ 2 < 1 := by
    have h1 : 0 < 1 - 1 / ((n : ℝ) + 2) := by
      have : (1 : ℝ) / ((n : ℝ) + 2) < 1 := by rw [div_lt_one (by positivity)]; linarith
      linarith
    have h2 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
      linarith
    nlinarith
  nlinarith [sq_pos_of_pos hzpos]

omit [Fact (0 < L)] in
/-- Equal classical Stokes fields on `closure (tube h)` yield the same kinematic boundary velocity. -/
theorem kinematicVelocity_eq_of_sameStokesFields
    {h : AddCircle L → ℝ} (hh : ∀ z : AddCircle L, 0 < h z)
    {u₁ u₂ : Velocity L} {p₁ p₂ : Pressure L}
    (hsame : SameStokesFields h u₁ u₂ p₁ p₂) (z : ℝ) :
    kinematicVelocity h u₁ z = kinematicVelocity h u₂ z := by
  have hwall := wall_mem_closure_tube hh z
  have hu : u₁ ((!₂[liftCircle L h z, 0] : EuclideanSpace ℝ (Fin 2)), (z : AddCircle L)) =
      u₂ ((!₂[liftCircle L h z, 0] : EuclideanSpace ℝ (Fin 2)), (z : AddCircle L)) :=
    hsame.1 hwall
  simp [kinematicVelocity, radialVelocity, axialVelocity, hu]

/-- Build `IsPositiveStokesEvolution` on `[0, T)` from a positive `C(Icc 0 T, LittleHolder L 3 ν)`
path solving the `G`-evolution equation. -/
theorem isPositiveStokesEvolution_of_fixedPoint
    {hν₀ : 0 < ν} {hν₁ : ν < 1}
    {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    {T : ℝ} (hT : 0 < T)
    {v : C(Set.Icc 0 T, LittleHolder L 3 ν)}
    (hv_pos : ∀ t : Set.Icc 0 T, ∀ z : AddCircle L, 0 < v t z)
    (hv_cont_deriv : Continuous (fun t : Set.Icc 0 T => G (v t)))
    (hv_deriv : ∀ t : Set.Icc 0 T,
      HasDerivWithinAt
        (fun r => Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
          (Set.IccExtend hT.le (⇑v) r))
        (G (v t)) (Set.Icc 0 T) t) :
    IsPositiveStokesEvolution η γ ν T
      (fun z => v ⟨0, Set.left_mem_Icc.mpr hT.le⟩ z)
      (fun t z => v (Set.projIcc 0 T hT.le t) z) := by
  classical
  let values₃ : ℝ → LittleHolder L 3 ν := fun t => v (Set.projIcc 0 T hT.le t)
  let values₂ : ℝ → LittleHolder L 2 ν := fun t =>
    Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le (values₃ t)
  let derivative₂ : ℝ → LittleHolder L 2 ν := fun t => G (values₃ t)
  let w : ℝ → AddCircle L → ℝ := fun t z => values₃ t z
  have hw0 : w 0 = fun z => v ⟨0, Set.left_mem_Icc.mpr hT.le⟩ z := by
    ext z
    simp [w, values₃]
  have hw_pos : ∀ t ∈ Set.Ico 0 T, ∀ z : AddCircle L, 0 < w t z := fun t _ z =>
    hv_pos (Set.projIcc 0 T hT.le t) z
  have hcont₃ : ContinuousOn values₃ (Set.Ico 0 T) :=
    (v.continuous.comp continuous_projIcc).continuousOn
  have hcont₂ : ContinuousOn values₂ (Set.Ico 0 T) :=
    (Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le).continuous.comp_continuousOn
      hcont₃
  have hcont_deriv : ContinuousOn derivative₂ (Set.Ico 0 T) :=
    (hv_cont_deriv.comp continuous_projIcc).continuousOn
  have hderiv_reg : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt values₂ (derivative₂ t) (Set.Ico 0 T) t := by
    intro t ht
    have hmem : t ∈ Set.Icc 0 T := Set.Ico_subset_Icc_self ht
    exact ((hv_deriv ⟨t, hmem⟩).mono Set.Ico_subset_Icc_self).congr_deriv
      (congrArg (fun x => G (v x)) (Set.projIcc_of_mem hT.le hmem).symm)
  have hreg : HasGraphTimeRegularity (Set.Ico 0 T) ν w :=
    ⟨values₃, values₂, derivative₂, hcont₃, hcont₂, hcont_deriv, fun _ _ => ⟨rfl, rfl⟩, hderiv_reg⟩
  have hstokes_pt : ∀ t : ℝ,
      ∃ u p, t ∈ Set.Ico 0 T → ClassicalStokes η γ (w t) u p ∧
        ∀ z : ℝ, liftCircle L (fun a => G (values₃ t) a) z = kinematicVelocity (w t) u z := by
    intro t
    obtain ⟨u, p, hcs, hkin⟩ := hG (values₃ t) (fun z => hv_pos _ z)
    exact ⟨u, p, fun _ => ⟨hcs, hkin⟩⟩
  let u : ℝ → Velocity L := fun t => Classical.choose (hstokes_pt t)
  let p : ℝ → Pressure L := fun t => Classical.choose (Classical.choose_spec (hstokes_pt t))
  refine ⟨hw0, hw_pos, hreg, u, p, ?_, ?_⟩
  · intro t ht
    exact ((Classical.choose_spec (Classical.choose_spec (hstokes_pt t))) ht).1
  · intro t ht z
    have hkin := ((Classical.choose_spec (Classical.choose_spec (hstokes_pt t))) ht).2 z
    rw [← hkin]
    have hdv := (evalLiftCLM L 2 ν z).hasFDerivAt.comp_hasDerivWithinAt t (hderiv_reg t ht)
    exact hdv

/-- Every `IsPositiveStokesEvolution` restricts on `[0, δ]` (`0 < δ < T`) to a path in
`C(Icc 0 δ, LittleHolder L 3 ν)` satisfying `d/dt v = G(v)`. -/
theorem fixedPoint_of_isPositiveStokesEvolution
    {hν₀ : 0 < ν} {hν₁ : ν < 1}
    (h_agree : ∀ g : LittleHolder L 3 ν, (∀ z : AddCircle L, 0 < g z) →
      ∀ u₁ p₁ u₂ p₂, ClassicalStokes η γ (fun z => g z) u₁ p₁ →
        ClassicalStokes η γ (fun z => g z) u₂ p₂ →
        ∀ z : ℝ, kinematicVelocity (fun z => g z) u₁ z = kinematicVelocity (fun z => g z) u₂ z)
    {G : LittleHolder L 3 ν → LittleHolder L 2 ν}
    (hG : Lemma03Statement.RepresentsStokesGraphVelocity η γ ν G)
    {T : ℝ} {x : LittleHolder L 3 ν} {w : ℝ → AddCircle L → ℝ}
    (hw : IsPositiveStokesEvolution η γ ν T (fun z => x z) w)
    {δ : ℝ} (hδ₀ : 0 < δ) (hδT : δ < T) :
    ∃ v : C(Set.Icc 0 δ, LittleHolder L 3 ν),
      (∀ t : Set.Icc 0 δ, ∀ z : AddCircle L, v t z = w t z) ∧
      v ⟨0, Set.left_mem_Icc.mpr hδ₀.le⟩ = x ∧
      (∀ t : Set.Icc 0 δ,
        HasDerivWithinAt
          (fun r => Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L) hν₀.le hν₁.le
            (Set.IccExtend hδ₀.le (⇑v) r))
          (G (v t)) (Set.Icc 0 δ) t) := by
  rcases hw with ⟨hw0, hw_pos, hreg, u, p, hcs, hkin⟩
  rcases hreg with ⟨values₃, values₂, derivative₂, hcont₃, _, _, hvals, hderiv₂⟩
  have hsub : Set.Icc 0 δ ⊆ Set.Ico 0 T := fun t ht => ⟨ht.1, ht.2.trans_lt hδT⟩
  let v : C(Set.Icc 0 δ, LittleHolder L 3 ν) :=
    ⟨fun t => values₃ t, continuousOn_iff_continuous_domRestrict.mp (hcont₃.mono hsub)⟩
  refine ⟨v, fun t z => ?_, ?_, fun t => ?_⟩
  · exact congrFun (hvals t (hsub t.property)).1 z
  · refine littleHolder_ext fun z => ?_
    have hz0 := congrFun (hvals 0 (hsub (Set.left_mem_Icc.mpr hδ₀.le))).1 z
    have hwx := congrFun hw0 z
    exact hz0.trans hwx
  · have ht_ico : (t : ℝ) ∈ Set.Ico 0 T := hsub t.property
    have hderiv_eq : derivative₂ t = G (v t) := by
      refine littleHolder_ext_lift fun z => ?_
      have hv_pos : ∀ z : AddCircle L, 0 < v t z := fun z => by
        have hvw : v t z = w t z := congrFun (hvals t ht_ico).1 z
        rw [hvw]
        exact hw_pos t ht_ico z
      obtain ⟨u', p', hcs', hkin'⟩ := hG (v t) hv_pos
      have hv_eq_w : (fun z => (v t) z) = w t := (hvals t ht_ico).1
      have hkin_eq := h_agree (v t) hv_pos u' p' (u t) (p t)
        (by simpa [hv_eq_w] using hcs') (by simpa [hv_eq_w] using hcs t ht_ico) z
      rw [hv_eq_w] at hkin_eq
      have hd₁ : HasDerivWithinAt (fun τ => liftCircle L (w τ) z)
          (liftCircle L (fun a => derivative₂ t a) z) (Set.Ico 0 T) t := by
        have hd := (evalLiftCLM L 2 ν z).hasFDerivAt.comp_hasDerivWithinAt
          (t : ℝ) (hderiv₂ t ht_ico)
        refine hd.congr (fun τ hτ => ?_) ?_
        · change liftCircle L (w τ) z = liftCircle L (fun a => values₂ τ a) z
          rw [(hvals τ hτ).2]
        · change liftCircle L (w t) z = liftCircle L (fun a => values₂ t a) z
          rw [(hvals t ht_ico).2]
      have hd₂ : HasDerivWithinAt (fun τ => liftCircle L (w τ) z)
          (kinematicVelocity (w t) (u t) z) (Set.Ico 0 T) t := hkin t ht_ico z
      have hudiff : UniqueDiffWithinAt ℝ (Set.Ico 0 T) t :=
        uniqueDiffOn_Ico 0 T t ht_ico
      have hd_eq : liftCircle L (fun a => derivative₂ t a) z = kinematicVelocity (w t) (u t) z :=
        (hd₁.derivWithin hudiff).symm.trans (hd₂.derivWithin hudiff)
      rw [← hv_eq_w] at hkin_eq hd_eq
      rw [hkin' z, hkin_eq, hd_eq]
    have heq_fn : Set.EqOn
        (fun r => Prop01AxialDerivative.lowerAxialOrder (k := 2) (Fact.out : 0 < L)
          hν₀.le hν₁.le (Set.IccExtend hδ₀.le (⇑v) r))
        values₂ (Set.Icc 0 δ) := by
      intro r hr
      refine littleHolder_ext fun z => ?_
      change (v (Set.projIcc 0 δ hδ₀.le r)) z = values₂ r z
      have hproj : (v (Set.projIcc 0 δ hδ₀.le r)) z = values₃ r z := by
        rw [Set.projIcc_of_mem hδ₀.le hr]
        rfl
      have hr_ico := hsub hr
      rw [hproj, congrFun (hvals r hr_ico).1 z, congrFun (hvals r hr_ico).2 z]
    have hd_sub := ((hderiv₂ t ht_ico).mono hsub).congr heq_fn (heq_fn t.property)
    rwa [hderiv_eq] at hd_sub

end EvolutionBridge

end DropFormation.Manuscript.S07.Prop01LinearOperators
