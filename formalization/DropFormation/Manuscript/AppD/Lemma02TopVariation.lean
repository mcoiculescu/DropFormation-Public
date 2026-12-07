import DropFormation.Manuscript.AppD.Lemma02FixedForceClosure
import DropFormation.Manuscript.AppD.Lemma02LinearVariation
import DropFormation.Manuscript.AppD.Lemma02FreezeAssemble

/-!
# Variation of the top direction from the frozen cylinder
-/

namespace DropFormation.Manuscript.AppD.Lemma02TopVariation

open Set
open scoped ContDiff
open AppC.Prop01RemoteGraphVelocity (WindowPerturbation windowGraph)
open Lemma02LineProducts Lemma02LinearVariation Lemma02FreezeAssemble Lemma02FixedForceClosure
open AppC.Lemma06Cutoff (windowCutoff windowCutoff_eq_zero)

noncomputable section

private local instance {k : ℕ} {α M : ℝ} :
    SeminormedAddCommGroup (LineSupportedHolderProfile k α M) :=
  (lineSupportedHolderSubmodule k α M).seminormedAddCommGroup

private local instance {k : ℕ} {α M : ℝ} :
    NormedSpace ℝ (LineSupportedHolderProfile k α M) :=
  (lineSupportedHolderSubmodule k α M).normedSpace

/-- The actual cylinder closure multiplier `6 A − θ I` on the line. -/
def frozenClosure {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ)
    (A : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α) :
    LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α :=
  (6 : ℝ) • A - θ • toVelocityCLM hα₀ hα₁

theorem frozenClosure_onReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ)
    (A : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α)
    (f : LineHolderProfile 2 α) (x : ℝ) :
    (frozenClosure hα₀ hα₁ θ A f).onReal x = 6 * (A f).onReal x - θ * f.onReal x := by
  have hSub (v z : LineHolderProfile 1 α) : (v - z).onReal x = v.onReal x - z.onReal x :=
    (LineHolderProfile.eval x).map_sub v z
  simp only [frozenClosure, sub_apply, smul_apply,
    hSub, LineHolderProfile.smul_onReal, Pi.smul_apply, smul_eq_mul, toVelocityCLM_onReal]

/-- The full frozen closure operator has a width-independent bound. -/
theorem norm_frozenClosure_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ)
    (A : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α) :
    ‖frozenClosure hα₀ hα₁ θ A‖ ≤ 6 * ‖A‖ + |θ| * 6 := by
  unfold frozenClosure
  refine (norm_sub_le _ _).trans ?_
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (show (0 : ℝ) ≤ 6 by norm_num)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_toVelocityCLM_le hα₀ hα₁) (abs_nonneg _))

/-- The derivative at the cylinder is the restriction of the real frozen
operator to the allowed compactly supported directions. -/
theorem fderiv_closureShape_atCylinder {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (θ : ℝ)
    (V : WindowPerturbation α M → LineHolderProfile 1 α)
    (A : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α)
    (hV : DifferentiableAt ℝ V (0 : WindowPerturbation α M))
    (hCylinder : ∀ v : WindowPerturbation α M, fderiv ℝ V 0 v = A v.val) :
    fderiv ℝ (closureShape hα₀ hα₁ θ V) 0 =
      (frozenClosure hα₀ hα₁ θ A).comp (lineSupportedHolderSubmodule 2 α (M + 1)).subtypeL := by
  apply ContinuousLinearMap.ext
  intro v
  apply Subtype.ext
  funext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  change (fderiv ℝ (closureShape hα₀ hα₁ θ V) 0 v).onReal x =
    (frozenClosure hα₀ hα₁ θ A v.val).onReal x
  rw [fderiv_closureShape_atCylinder_onReal hα₀ hα₁ θ V A hV hCylinder, frozenClosure_onReal]; rfl

/-- Multiplying the supported direction by the actual cube of the graph radius. -/
def cubeDirection {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (w v : WindowPerturbation α M) : WindowPerturbation α M :=
  mulSupportedCLM hα₀ hα₁ M (graphCube hα₀ hα₁ w.val) v

theorem cubeDirection_onReal {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (w v : WindowPerturbation α M) (x : ℝ) :
    (cubeDirection hα₀ hα₁ w v).onReal x = windowGraph 1 w x ^ (3 : ℕ) * v.onReal x := by
  simp only [cubeDirection, mulSupportedCLM_onReal, graphCube_onReal, windowGraph]; rfl

/-- The near direction, multiplied by the cube of the comparison radius,
is the actual fourth jet with the inner cutoff. -/
theorem cubeDirection_eq_cutoffFourth {α M N : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {h : ℝ → ℝ} (w v : WindowPerturbation α M) (hN : 0 < N) (hWidth : 3 * N / 4 ≤ M / 2)
    (hCommon : ∀ x, |x| ≤ M / 2 → windowGraph 1 w x = h x)
    (hNear : ∀ x, v.onReal x = windowCutoff N x * iteratedDeriv 4 h x) (x : ℝ) :
    (cubeDirection hα₀ hα₁ w v).onReal x =
      windowCutoff N x * (h x ^ (3 : ℕ) * iteratedDeriv 4 h x) := by
  rw [cubeDirection_onReal, hNear]
  by_cases hx : |x| ≤ M / 2
  · rw [hCommon x hx]
    ring
  · have hOff : (3 / 4 : ℝ) * N ≤ |x| := by linarith only [hWidth, lt_of_not_ge hx]
    simp only [windowCutoff_eq_zero hN hOff, zero_mul, mul_zero]

/-- The top variation lives in the `C^{1+α}` output space. -/
def topVariation {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (G : WindowPerturbation α M → LineHolderProfile 1 α)
    (P : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α) (w v : WindowPerturbation α M) :
    LineHolderProfile 1 α :=
  mulVelocityCLM hα₀ hα₁ (graphCube hα₀ hα₁ w.val) (fderiv ℝ G w v) -
    P (cubeDirection hα₀ hα₁ w v).val

theorem topVariation_onReal {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (G : WindowPerturbation α M → LineHolderProfile 1 α)
    (P : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α) (w v : WindowPerturbation α M) (x : ℝ) :
    (topVariation hα₀ hα₁ G P w v).onReal x =
      windowGraph 1 w x ^ (3 : ℕ) * (fderiv ℝ G w v).onReal x - (P (cubeDirection hα₀ hα₁ w v).val).onReal x := by
  rw [topVariation, show ∀ f g : LineHolderProfile 1 α, (f - g).onReal x = f.onReal x - g.onReal x from
    (LineHolderProfile.eval x).map_sub]
  simp only [mulVelocityCLM_onReal, graphCube_onReal, windowGraph]; rfl

/-- The top near direction gains a factor of the perturbation radius
when compared with the exact cylinder multiplier. -/
theorem norm_topVariation_le {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (G : WindowPerturbation α M → LineHolderProfile 1 α)
    (P : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α)
    (w v : WindowPerturbation α M) {K : ℝ} (hw : ‖w‖ ≤ 1)
    (hCylinder : fderiv ℝ G 0 = P.comp (lineSupportedHolderSubmodule 2 α (M + 1)).subtypeL)
    (hA : ‖iteratedFDeriv ℝ 1 G w‖ ≤ K) (hP : ‖P‖ ≤ K)
    (hDiff : ∀ z ∈ segment ℝ 0 w, ContDiffAt ℝ 2 G z)
    (hBound : ∀ z ∈ segment ℝ 0 w, ‖iteratedFDeriv ℝ 2 G z‖ ≤ K) :
    ‖topVariation hα₀ hα₁ G P w v‖ ≤ (2 * 128 * 16771 + 1) * K * ‖w‖ * ‖v‖ := by
  let inc := (lineSupportedHolderSubmodule 2 α (M + 1)).subtypeL
  let lin := P.comp inc
  have hInc : ‖inc‖ ≤ 1 := Submodule.norm_subtypeL_le _
  have hLin : ‖lin‖ ≤ K := by
    calc
      _ ≤ ‖P‖ * ‖inc‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖P‖ * 1 := mul_le_mul_of_nonneg_left hInc (norm_nonneg _)
      _ ≤ K := by simpa only [mul_one] using hP
  have hA' : ‖fderiv ℝ G w‖ ≤ K := by simpa only [norm_iteratedFDeriv_one] using hA
  have hDiff' (z : WindowPerturbation α M) (hz : z ∈ segment ℝ 0 w) :
      DifferentiableAt ℝ (fderiv ℝ G) z := by
    have h : ContDiffAt ℝ 1 (fderiv ℝ G) z := (hDiff z hz).fderiv_right (by norm_num)
    exact h.differentiableAt_one
  have hBound' (z : WindowPerturbation α M) (hz : z ∈ segment ℝ 0 w) :
      ‖fderiv ℝ (fderiv ℝ G) z‖ ≤ K := by
    rw [← norm_iteratedFDeriv_one (fderiv ℝ G), norm_iteratedFDeriv_fderiv]
    exact hBound z hz
  have h := norm_cube_weighted_fderivVariation_le
    (mulSupportedCLM hα₀ hα₁ M) (mulVelocityCLM hα₀ hα₁) G lin
    (graphCube hα₀ hα₁ w.val) (oneProfile α) v w
    (mulSupportedCLM_one (M := M) hα₀ hα₁) (mulVelocityCLM_one hα₀ hα₁)
    (norm_mulSupportedCLM_le hα₀ hα₁ M) ((norm_mulVelocityCLM_le hα₀ hα₁).trans (by norm_num))
    hCylinder hA' hLin (norm_graphCube_sub_one_le hα₀ hα₁ w.val hw) hDiff' hBound'
  change ‖topVariation hα₀ hα₁ G P w v‖ ≤ _ at h
  exact h.trans_eq (by ring)

/-- The cutoff estimates give one width factor and five powers of the
frame parameter in the near variation. -/
theorem norm_topVariation_graded {α M p u A B K : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (G : WindowPerturbation α M → LineHolderProfile 1 α)
    (P : LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α)
    (w v : WindowPerturbation α M) (hM : 0 ≤ M) (hu : 0 ≤ u) (hA : 0 ≤ A)
    (hK : 0 ≤ K) (hw : ‖w‖ ≤ 1) (hW : ‖w‖ ≤ A * (M * u)) (hV : ‖v‖ ≤ B * u ^ (4 : ℕ))
    (hCylinder : fderiv ℝ G 0 = P.comp (lineSupportedHolderSubmodule 2 α (M + 1)).subtypeL)
    (hFirst : ‖iteratedFDeriv ℝ 1 G w‖ ≤ K * (1 + M) ^ p)
    (hP : ‖P‖ ≤ K * (1 + M) ^ p)
    (hDiff : ∀ z ∈ segment ℝ 0 w, ContDiffAt ℝ 2 G z)
    (hSecond : ∀ z ∈ segment ℝ 0 w, ‖iteratedFDeriv ℝ 2 G z‖ ≤ K * (1 + M) ^ p) :
    ‖topVariation hα₀ hα₁ G P w v‖ ≤
      ((2 * 128 * 16771 + 1) * K * A * B) * (1 + M) ^ (p + 1) * u ^ (5 : ℕ) := by
  let C : ℝ := 2 * 128 * 16771 + 1
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hWidth : 0 < 1 + M := by linarith only [hM]
  have hWeight : 0 ≤ (1 + M) ^ p := Real.rpow_nonneg hWidth.le _
  have hCoeff : 0 ≤ C * (K * (1 + M) ^ p) := mul_nonneg hC (mul_nonneg hK hWeight)
  have hW' := hW.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hu) hA)
  calc
    _ ≤ C * (K * (1 + M) ^ p) * ‖w‖ * ‖v‖ :=
      norm_topVariation_le hα₀ hα₁ G P w v hw hCylinder hFirst hP hDiff hSecond
    _ ≤ C * (K * (1 + M) ^ p) * (A * ((1 + M) * u)) * (B * u ^ (4 : ℕ)) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hW' hCoeff) hV (norm_nonneg _)
        (mul_nonneg hCoeff (mul_nonneg hA (mul_nonneg hWidth.le hu)))
    _ = _ := by
      rw [Real.rpow_add hWidth, Real.rpow_one]
      dsimp only [C]
      ring

/-- The output norm gives the spatial derivative at each label in the frame. -/
theorem hasDerivAt_of_topVariation_norm {α : ℝ} (q : LineHolderProfile 1 α) {C : ℝ}
    (hC : ‖q‖ ≤ C) (x : ℝ) :
    HasDerivAt q.onReal (deriv q.onReal x) x ∧ |deriv q.onReal x| ≤ C := by
  refine ⟨(q.contDiff.differentiable (by norm_num) x).hasDerivAt, ?_⟩
  exact (by simpa only [iteratedDeriv_one] using q.abs_iteratedDeriv_le (le_refl 1) x :
    |deriv q.onReal x| ≤ ‖q‖).trans hC

end

end DropFormation.Manuscript.AppD.Lemma02TopVariation
