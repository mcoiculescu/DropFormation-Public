import DropFormation.Definitions.LineHolder
import DropFormation.Manuscript.S06.Prop01ClosureJets
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Hölder multiplication in the frozen frame

The product with the cube of the localized graph acts on supported incoming
directions and on the full real-line velocity space.
-/

namespace DropFormation.Manuscript.AppD.Lemma02LineProducts

open Set S06.Prop01ClosureJets
open scoped BigOperators ContDiff

noncomputable section

private local instance {k : ℕ} {α M : ℝ} :
    SeminormedAddCommGroup (LineSupportedHolderProfile k α M) :=
  (lineSupportedHolderSubmodule k α M).seminormedAddCommGroup

private local instance {k : ℕ} {α M : ℝ} :
    NormedSpace ℝ (LineSupportedHolderProfile k α M) :=
  (lineSupportedHolderSubmodule k α M).normedSpace

private theorem eq_of_onReal {k : ℕ} {α : ℝ} {f g : LineHolderProfile k α}
    (h : ∀ x, f.onReal x = g.onReal x) : f = g := by
  apply Subtype.ext
  funext z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  exact h x

private theorem onReal_sub {k : ℕ} {α : ℝ} (f g : LineHolderProfile k α) (x : ℝ) :
    (f - g).onReal x = f.onReal x - g.onReal x :=
  (LineHolderProfile.eval x).map_sub f g

/-- All lower jets have a Hölder increment on the full line. Small
separations use a derivative bound and large separations use two suprema. -/
private theorem lineJetBounds {k m : ℕ} {α : ℝ} (hkm : k ≤ m)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (f : LineHolderProfile m α) :
    JetBounds univ k α (2 * ‖f‖) f.onReal := by
  have hf : ContDiff ℝ k f.onReal := f.contDiff.of_le (by exact_mod_cast hkm)
  have hDouble : ‖f‖ ≤ 2 * ‖f‖ := by linarith [norm_nonneg f]
  refine ⟨by positivity, fun _ _ => hf.contDiffAt,
    fun j hj x _ => (f.abs_iteratedDeriv_le (hj.trans hkm) x).trans hDouble, ?_⟩
  intro j hj x _ y _
  have hjm := hj.trans hkm
  by_cases hTop : j = m
  · subst j
    exact (f.abs_topJet_sub_le y x).trans (mul_le_mul_of_nonneg_right hDouble
      (Real.rpow_nonneg (abs_nonneg (y - x)) α))
  by_cases hNear : |y - x| ≤ 1
  · have hjlt := lt_of_le_of_ne hjm hTop
    have hDiff : Differentiable ℝ (iteratedDeriv j f.onReal) :=
      f.contDiff.differentiable_iteratedDeriv j (by exact_mod_cast hjlt)
    have hDeriv (z : ℝ) : ‖deriv (iteratedDeriv j f.onReal) z‖ ≤ ‖f‖ := by
      rw [← iteratedDeriv_succ, Real.norm_eq_abs]
      exact f.abs_iteratedDeriv_le (by omega) z
    have hLip := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (fun z _ => hDiff z) (fun z _ => hDeriv z) convex_univ (mem_univ x) (mem_univ y)
    calc
      _ ≤ ‖f‖ * |y - x| := by simpa only [Real.norm_eq_abs] using hLip
      _ ≤ ‖f‖ * |y - x| ^ α := mul_le_mul_of_nonneg_left
        (Real.self_le_rpow_of_le_one (abs_nonneg _) hNear hα₁) (norm_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hDouble (Real.rpow_nonneg (abs_nonneg _) _)
  · have hLarge : 1 ≤ |y - x| := le_of_lt (lt_of_not_ge hNear)
    calc
      _ ≤ |iteratedDeriv j f.onReal y| + |iteratedDeriv j f.onReal x| := abs_sub _ _
      _ ≤ 2 * ‖f‖ := by linarith only [f.abs_iteratedDeriv_le hjm x, f.abs_iteratedDeriv_le hjm y]
      _ ≤ _ := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hLarge hα₀)

private def ofJetBounds {k : ℕ} {α B : ℝ} {f : ℝ → ℝ} (h : JetBounds univ k α B f) :
    LineHolderProfile k α :=
  LineHolderProfile.ofBounds (contDiff_iff_contDiffAt.mpr fun x => h.smooth x (mem_univ _))
    h.nonneg (fun j hj x => h.pointwise j hj x (mem_univ _))
    (fun x y => h.increment k le_rfl y (mem_univ _) x (mem_univ _))

@[simp] private theorem ofJetBounds_onReal {k : ℕ} {α B : ℝ} {f : ℝ → ℝ}
    (h : JetBounds univ k α B f) : (ofJetBounds h).onReal = f := rfl

private theorem norm_ofJetBounds_le {k : ℕ} {α B : ℝ} {f : ℝ → ℝ}
    (h : JetBounds univ k α B f) : ‖ofJetBounds h‖ ≤ ((k : ℝ) + 2) * B := by
  unfold ofJetBounds
  refine (LineHolderProfile.norm_ofBounds_le _ _ _ _).trans_eq ?_
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  ring

private def toVelocityLinearMap {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    LineHolderProfile 2 α →ₗ[ℝ] LineHolderProfile 1 α where
  toFun := fun f => ofJetBounds (lineJetBounds (by decide : 1 ≤ 2) hα₀ hα₁ f)
  map_add' := fun _ _ => eq_of_onReal fun x => by rfl
  map_smul' := fun _ _ => eq_of_onReal fun x => by rfl

private theorem norm_toVelocityLinearMap_apply_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LineHolderProfile 2 α) : ‖toVelocityLinearMap hα₀ hα₁ f‖ ≤ 6 * ‖f‖ :=
  (norm_ofJetBounds_le (lineJetBounds (by decide : 1 ≤ 2) hα₀ hα₁ f)).trans_eq (by ring)

/-- The real-line inclusion (C^{2+α}	o C^{1+α}) leaves values unchanged. -/
def toVelocityCLM {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α :=
  (toVelocityLinearMap hα₀ hα₁).mkContinuous 6 (norm_toVelocityLinearMap_apply_le hα₀ hα₁)

@[simp] theorem toVelocityCLM_onReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LineHolderProfile 2 α) (x : ℝ) : (toVelocityCLM hα₀ hα₁ f).onReal x = f.onReal x := rfl

theorem norm_toVelocityCLM_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ‖toVelocityCLM hα₀ hα₁‖ ≤ 6 :=
  LinearMap.mkContinuous_norm_le _ (by norm_num) (norm_toVelocityLinearMap_apply_le hα₀ hα₁)

private def productConstant (k : ℕ) : ℝ := ((k : ℝ) + 2) * (2 : ℝ) ^ (k + 3)

private def profileMul {k m : ℕ} {α : ℝ} (hkm : k ≤ m) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LineHolderProfile m α) (g : LineHolderProfile k α) : LineHolderProfile k α :=
  ofJetBounds ((lineJetBounds hkm hα₀ hα₁ f).mul (lineJetBounds le_rfl hα₀ hα₁ g))

@[simp] private theorem profileMul_onReal {k m : ℕ} {α : ℝ} (hkm : k ≤ m)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (f : LineHolderProfile m α) (g : LineHolderProfile k α)
    (x : ℝ) : (profileMul hkm hα₀ hα₁ f g).onReal x = f.onReal x * g.onReal x := rfl

private theorem norm_profileMul_le {k m : ℕ} {α : ℝ} (hkm : k ≤ m)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (f : LineHolderProfile m α) (g : LineHolderProfile k α) :
    ‖profileMul hkm hα₀ hα₁ f g‖ ≤ productConstant k * ‖f‖ * ‖g‖ := by
  unfold profileMul
  refine (norm_ofJetBounds_le _).trans_eq ?_
  unfold productConstant
  rw [show k + 3 = (k + 1) + 2 by omega, pow_add]
  ring

private def mulLinearMap {k m : ℕ} {α : ℝ} (hkm : k ≤ m) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    LineHolderProfile m α →ₗ[ℝ] LineHolderProfile k α →ₗ[ℝ] LineHolderProfile k α :=
  LinearMap.mk₂ ℝ (profileMul hkm hα₀ hα₁)
    (fun _ _ _ => eq_of_onReal fun x => by simp [add_mul])
    (fun _ _ _ => eq_of_onReal fun x => by simp [smul_eq_mul, mul_assoc])
    (fun _ _ _ => eq_of_onReal fun x => by simp [mul_add])
    (fun _ _ _ => eq_of_onReal fun x => by simp [smul_eq_mul, mul_left_comm])

private def mulCLM {k m : ℕ} {α : ℝ} (hkm : k ≤ m) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    LineHolderProfile m α →L[ℝ] LineHolderProfile k α →L[ℝ] LineHolderProfile k α :=
  LinearMap.mkContinuous₂ (mulLinearMap hkm hα₀ hα₁) (productConstant k)
    (norm_profileMul_le hkm hα₀ hα₁)

private theorem norm_mulCLM_le {k m : ℕ} {α : ℝ} (hkm : k ≤ m)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) : ‖mulCLM hkm hα₀ hα₁‖ ≤ productConstant k :=
  LinearMap.mkContinuous₂_norm_le _ (by unfold productConstant; positivity)
    (norm_profileMul_le hkm hα₀ hα₁)

/-- Multiplication by a (C^{2+α}) coefficient on (C^{1+α}) velocities. -/
def mulVelocityCLM {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    LineHolderProfile 2 α →L[ℝ] LineHolderProfile 1 α →L[ℝ] LineHolderProfile 1 α :=
  mulCLM (by decide : 1 ≤ 2) hα₀ hα₁

@[simp] theorem mulVelocityCLM_onReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LineHolderProfile 2 α) (g : LineHolderProfile 1 α) (x : ℝ) :
    (mulVelocityCLM hα₀ hα₁ f g).onReal x = f.onReal x * g.onReal x := rfl

theorem norm_mulVelocityCLM_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    ‖mulVelocityCLM hα₀ hα₁‖ ≤ 48 := by
  exact (norm_mulCLM_le (by decide : 1 ≤ 2) hα₀ hα₁).trans_eq (by norm_num [productConstant])

private def supportedProduct {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LineHolderProfile 2 α) (g : LineSupportedHolderProfile 2 α (M + 1)) :
    LineSupportedHolderProfile 2 α (M + 1) :=
  ⟨profileMul le_rfl hα₀ hα₁ f g.val, fun x hx => by
    rw [profileMul_onReal, show g.val.onReal x = 0 from g.zero_of_not_mem hx, mul_zero]⟩

private def mulSupportedLinearMap {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (M : ℝ) :
    LineHolderProfile 2 α →ₗ[ℝ] LineSupportedHolderProfile 2 α (M + 1) →ₗ[ℝ]
      LineSupportedHolderProfile 2 α (M + 1) :=
  LinearMap.mk₂ ℝ (supportedProduct hα₀ hα₁)
    (fun _ _ _ => Subtype.ext (eq_of_onReal fun x => by simp [supportedProduct, add_mul]))
    (fun _ _ _ => Subtype.ext (eq_of_onReal fun x => by simp [supportedProduct, smul_eq_mul, mul_assoc]))
    (fun _ _ _ => Subtype.ext (eq_of_onReal fun x => by simp [supportedProduct, mul_add]))
    (fun _ _ _ => Subtype.ext (eq_of_onReal fun x => by simp [supportedProduct, smul_eq_mul, mul_left_comm]))

private theorem norm_supportedProduct_le {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LineHolderProfile 2 α) (g : LineSupportedHolderProfile 2 α (M + 1)) :
    ‖supportedProduct hα₀ hα₁ f g‖ ≤ productConstant 2 * ‖f‖ * ‖g‖ :=
  norm_profileMul_le le_rfl hα₀ hα₁ f g.val

/-- Multiplication on perturbations preserves the enlarged support interval. -/
def mulSupportedCLM {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (M : ℝ) :
    LineHolderProfile 2 α →L[ℝ] LineSupportedHolderProfile 2 α (M + 1) →L[ℝ]
      LineSupportedHolderProfile 2 α (M + 1) :=
  LinearMap.mkContinuous₂ (mulSupportedLinearMap hα₀ hα₁ M) (productConstant 2)
    (norm_supportedProduct_le hα₀ hα₁)

@[simp] theorem mulSupportedCLM_onReal {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (f : LineHolderProfile 2 α) (g : LineSupportedHolderProfile 2 α (M + 1)) (x : ℝ) :
    (mulSupportedCLM hα₀ hα₁ M f g).onReal x = f.onReal x * g.onReal x := rfl

theorem norm_mulSupportedCLM_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (M : ℝ) :
    ‖mulSupportedCLM hα₀ hα₁ M‖ ≤ 128 := by
  unfold mulSupportedCLM
  exact (LinearMap.mkContinuous₂_norm_le _ (by norm_num [productConstant])
    (norm_supportedProduct_le hα₀ hα₁ (M := M))).trans_eq (by norm_num [productConstant])

/-- The constant one in the ambient Hölder space of coefficients. -/
def oneProfile (α : ℝ) : LineHolderProfile 2 α :=
  ofJetBounds (JetBounds.const (K := univ) (k := 2) (α := α) 1)

@[simp] theorem oneProfile_onReal (α x : ℝ) : (oneProfile α).onReal x = 1 := rfl

@[simp] theorem mulVelocityCLM_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (g : LineHolderProfile 1 α) : mulVelocityCLM hα₀ hα₁ (oneProfile α) g = g :=
  eq_of_onReal fun x => by simp

@[simp] theorem mulSupportedCLM_one {α M : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (g : LineSupportedHolderProfile 2 α (M + 1)) : mulSupportedCLM hα₀ hα₁ M (oneProfile α) g = g := by
  apply Subtype.ext
  apply eq_of_onReal
  intro x
  change (mulSupportedCLM hα₀ hα₁ M (oneProfile α) g).onReal x = g.onReal x
  simp

/-- The cube of the unit-radius graph with perturbation (w). -/
def graphCube {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (w : LineHolderProfile 2 α) :
    LineHolderProfile 2 α :=
  let b := oneProfile α + w
  profileMul le_rfl hα₀ hα₁ (profileMul le_rfl hα₀ hα₁ b b) b

@[simp] theorem graphCube_onReal {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (w : LineHolderProfile 2 α) (x : ℝ) :
    (graphCube hα₀ hα₁ w).onReal x = (1 + w.onReal x) ^ (3 : ℕ) := by
  simp [graphCube, pow_succ]

/-- The cubic weight changes by a constant times the perturbation norm on the unit ball. -/
theorem norm_graphCube_sub_one_le {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (w : LineHolderProfile 2 α) (hw : ‖w‖ ≤ 1) :
    ‖graphCube hα₀ hα₁ w - oneProfile α‖ ≤ 16771 * ‖w‖ := by
  let square := profileMul le_rfl hα₀ hα₁ w w
  let cube := profileMul le_rfl hα₀ hα₁ square w
  have hExpansion : graphCube hα₀ hα₁ w - oneProfile α = (3 : ℝ) • w + (3 : ℝ) • square + cube := by
    apply eq_of_onReal
    intro x
    simp only [onReal_sub, graphCube_onReal, oneProfile_onReal, LineHolderProfile.add_onReal,
      LineHolderProfile.smul_onReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, square, cube,
      profileMul_onReal]
    ring
  have hs : ‖square‖ ≤ 128 * ‖w‖ := by
    have h := norm_profileMul_le le_rfl hα₀ hα₁ w w
    norm_num [productConstant] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hw)
  have hc : ‖cube‖ ≤ 16384 * ‖w‖ := by
    have h := norm_profileMul_le le_rfl hα₀ hα₁ square w
    norm_num [productConstant] at h
    calc
      _ ≤ 128 * ‖square‖ * ‖w‖ := h
      _ ≤ 128 * ‖square‖ := mul_le_of_le_one_right (by positivity) hw
      _ ≤ 128 * (128 * ‖w‖) := mul_le_mul_of_nonneg_left hs (by norm_num)
      _ = _ := by ring
  rw [hExpansion]
  calc
    _ ≤ ‖(3 : ℝ) • w‖ + ‖(3 : ℝ) • square‖ + ‖cube‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le (3 • w) (3 • square)) le_rfl)
    _ ≤ _ := by
      simp only [norm_smul, Real.norm_eq_abs, show |(3 : ℝ)| = 3 by norm_num]
      linarith only [mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 3), hc]

end

end DropFormation.Manuscript.AppD.Lemma02LineProducts
