import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Compact-frequency tests for Lemma D.1

The function and its first two derivatives give a normed ambient space for
compact-frequency tests. The product law is the second-order Leibniz rule.
-/

set_option autoImplicit false

namespace DropFormation.Manuscript.AppD.Lemma01WeakJets

open Set

abbrev Jet := ℂ × ℂ × ℂ

abbrev JetSpace (R : ℝ) := C(Icc (-R) R, Jet)

def jetMul (u v : Jet) : Jet :=
  (u.1 * v.1, u.2.1 * v.1 + u.1 * v.2.1, u.2.2 * v.1 + 2 * u.2.1 * v.2.1 + u.1 * v.2.2)

theorem norm_jetMul_le (u v : Jet) : ‖jetMul u v‖ ≤ 4 * ‖u‖ * ‖v‖ := by
  have hu₁ : ‖u.1‖ ≤ ‖u‖ := le_max_left _ _
  have hu₂ : ‖u.2.1‖ ≤ ‖u‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hu₃ : ‖u.2.2‖ ≤ ‖u‖ := (le_max_right _ _).trans (le_max_right _ _)
  have hv₁ : ‖v.1‖ ≤ ‖v‖ := le_max_left _ _
  have hv₂ : ‖v.2.1‖ ≤ ‖v‖ := (le_max_left _ _).trans (le_max_right _ _)
  have hv₃ : ‖v.2.2‖ ≤ ‖v‖ := (le_max_right _ _).trans (le_max_right _ _)
  have h (a b : ℂ) (ha : ‖a‖ ≤ ‖u‖) (hb : ‖b‖ ≤ ‖v‖) : ‖a * b‖ ≤ ‖u‖ * ‖v‖ := by
    rw [norm_mul]
    exact mul_le_mul ha hb (norm_nonneg _) (norm_nonneg _)
  have hz : 0 ≤ ‖u‖ * ‖v‖ := by positivity
  have h₁ := h _ _ hu₁ hv₁
  have h₂ := (norm_add_le _ _).trans (add_le_add (h _ _ hu₂ hv₁) (h _ _ hu₁ hv₂))
  have hmiddle : ‖(2 : ℂ) * u.2.1 * v.2.1‖ ≤ 2 * (‖u‖ * ‖v‖) := by
    rw [mul_assoc, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num]
    exact mul_le_mul_of_nonneg_left (h _ _ hu₂ hv₂) (by norm_num)
  have h₃ := (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (h _ _ hu₃ hv₁) hmiddle)) (h _ _ hu₁ hv₃))
  rw [jetMul, Prod.norm_def, Prod.norm_def]
  exact max_le (by linarith) (max_le (by linarith) (by linarith))

noncomputable def mulJets {R : ℝ} (u v : JetSpace R) : JetSpace R where
  toFun x := jetMul (u x) (v x)
  continuous_toFun := by unfold jetMul; fun_prop

@[simp]
theorem mulJets_apply {R : ℝ} (u v : JetSpace R) (x : Icc (-R) R) :
    mulJets u v x = jetMul (u x) (v x) := rfl

theorem boundedBilinear_mulJets (R : ℝ) :
    IsBoundedBilinearMap ℝ (fun p : JetSpace R × JetSpace R => mulJets p.1 p.2) := by
  refine ⟨?_, ?_, ?_, ?_, 4, by norm_num, ?_⟩
  · intro x y z
    ext k <;> simp [jetMul] <;> ring
  · intro c x y
    ext k <;> simp [jetMul, Complex.real_smul] <;> ring
  · intro x y z
    ext k <;> simp [jetMul] <;> ring
  · intro c x y
    ext k <;> simp [jetMul, Complex.real_smul] <;> ring
  · intro x y
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro k
    exact (norm_jetMul_le _ _).trans (mul_le_mul (mul_le_mul_of_nonneg_left
      (ContinuousMap.norm_coe_le_norm x k) (by norm_num))
      (ContinuousMap.norm_coe_le_norm y k) (norm_nonneg _) (by positivity))

noncomputable def multiplierOnJets (R : ℝ) : JetSpace R →L[ℝ] JetSpace R →L[ℝ] JetSpace R :=
  (boundedBilinear_mulJets R).toContinuousLinearMap

@[simp]
theorem multiplierOnJets_apply {R : ℝ} (u v : JetSpace R) :
    multiplierOnJets R u v = mulJets u v := rfl

noncomputable def jetEmbedding (R : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) : JetSpace R :=
  ⟨fun x => (f x.1, deriv f x.1, deriv (deriv f) x.1),
    (hf.continuous.prodMk ((hf.continuous_deriv (by norm_num)).prodMk
      ((hf.deriv' (n := 1)).continuous_deriv_one))).comp continuous_subtype_val⟩

@[simp]
theorem jetEmbedding_apply (R : ℝ) (f : ℝ → ℂ) (hf : ContDiff ℝ 2 f) (x : Icc (-R) R) :
    jetEmbedding R f hf x = (f x.1, deriv f x.1, deriv (deriv f) x.1) := rfl

theorem jetEmbedding_mul {R : ℝ} {f g : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g) :
    mulJets (jetEmbedding R f hf) (jetEmbedding R g hg) = jetEmbedding R (f * g) (hf.mul hg) := by
  have hf' := hf.differentiable (by norm_num)
  have hg' := hg.differentiable (by norm_num)
  have hdf := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have hdg := (hg.deriv' (n := 1)).differentiable (by norm_num)
  have hprod : deriv (f * g) = fun x => deriv f x * g x + f x * deriv g x :=
    funext fun x => deriv_mul (hf' x) (hg' x)
  ext x <;> simp only [mulJets_apply, jetEmbedding_apply, jetMul, hprod, Pi.mul_apply]
  have hsec := (HasDerivAt.add ((hdf x.1).hasDerivAt.mul (hg' x.1).hasDerivAt)
    ((hf' x.1).hasDerivAt.mul (hdg x.1).hasDerivAt)).deriv
  change _ = deriv (deriv f * g + f * deriv g) x.1
  rw [hsec]
  ring

end DropFormation.Manuscript.AppD.Lemma01WeakJets
