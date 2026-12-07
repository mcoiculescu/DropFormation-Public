import DropFormation.Manuscript.AppD.Lemma02FrameOperator
import DropFormation.Manuscript.AppF.FrameJet
import DropFormation.Manuscript.S02.Prop01Labels
import Mathlib.Analysis.Calculus.ContDiff.Deriv

/-!
# The physical volume label in the frozen frame
-/

namespace DropFormation.Manuscript.AppD.Lemma02PhysicalFrame

open Filter Set
open scoped ContDiff Topology
open Lemma02FrameOperator
open AppF.Lemma03 S02.Prop01Labels

noncomputable section

/-- The derivative `H³ ∂ₛ` at fixed time on the volume-label lift. -/
def labelDerivative (H f : ℝ → ℝ) (s : ℝ) : ℝ := H s ^ (3 : ℕ) * deriv f s

theorem contDiff_iterate_labelDerivative {H f : ℝ → ℝ} (hH : ContDiff ℝ ∞ H)
    (hf : ContDiff ℝ ∞ f) (j : ℕ) : ContDiff ℝ ∞ (((labelDerivative H)^[j]) f) := by
  induction j with
  | zero => exact hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hd := (contDiff_infty_iff_deriv.mp ih).2
    exact (hH.pow 3).mul hd

theorem contDiff_iterate_labelDerivative_of_le {H f : ℝ → ℝ} {n : ℕ}
    (hH : ContDiff ℝ n H) (hf : ContDiff ℝ n f) {j : ℕ} (hj : j ≤ n) :
    ContDiff ℝ ((n - j : ℕ) : ℕ∞ω) (((labelDerivative H)^[j]) f) := by
  induction j with
  | zero => simpa only [Nat.sub_zero, Function.iterate_zero, id_eq] using hf
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have hPrev : ContDiff ℝ (((n - j - 1 + 1 : ℕ) : ℕ∞ω)) (((labelDerivative H)^[j]) f) := by
      have heq : n - j - 1 + 1 = n - j := by omega
      simpa only [heq] using ih (by omega)
    have hd : ContDiff ℝ (((n - j - 1 : ℕ) : ℕ∞ω)) (deriv (((labelDerivative H)^[j]) f)) := by
      rw [Nat.cast_add, Nat.cast_one] at hPrev
      exact (contDiff_succ_iff_deriv.mp hPrev).2.2
    have hH' : ContDiff ℝ (((n - (j + 1) : ℕ) : ℕ∞ω)) (H ^ 3) :=
      (hH.pow 3).of_le (by exact_mod_cast (by omega : n - (j + 1) ≤ n))
    have hSub : n - j - 1 = n - (j + 1) := by omega
    rw [hSub] at hd
    exact hH'.mul hd

/-- The affine spatial dilation of Proposition 2.1's actual volume label. -/
theorem hasDerivAt_frameVolumeLabel {h Q : ℝ → ℝ → ℝ} {z₀ t₀ t Z H₁ : ℝ}
    (hh : Continuous (fun z => h z t)) (h₁ : H₁ ≠ 0) (x : ℝ) :
    HasDerivAt (fun y => volumeLabel h Q z₀ t₀ (Z + H₁ * y) t)
      (H₁ ^ (3 : ℕ) * (radiusFrame (fun z => h z t) Z H₁ x) ^ (2 : ℕ)) x := by
  have hAff : HasDerivAt (fun y : ℝ => Z + H₁ * y) H₁ x := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id x).const_mul H₁).const_add Z
  have h := (hasDerivAt_volumeLabel_axial (Q := Q) z₀ t₀ (Z + H₁ * x) t hh).comp x hAff
  refine h.congr_deriv ?_
  unfold radiusFrame
  field_simp [h₁]

/-- Every iterated label derivative pulls back to the same iterate of
`h ∂ₓ` in the single Eulerian frame. -/
theorem frameDerivative_iterate_comp_label {h H f s : ℝ → ℝ} {H₁ : ℝ}
    (hH : ContDiff ℝ ∞ H) (hf : ContDiff ℝ ∞ f)
    (hHeight : ∀ x, H (s x) = H₁ * h x)
    (hLabel : ∀ x, HasDerivAt s (H₁ ^ (3 : ℕ) * h x ^ (2 : ℕ)) x) (j : ℕ) :
    ((frameDerivative h)^[j]) (f ∘ s) = (((labelDerivative H)^[j]) f) ∘ s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    funext x
    have hReg := contDiff_iterate_labelDerivative hH hf j
    have hChain := ((hReg.differentiable (by norm_num) (s x)).hasDerivAt).comp x (hLabel x)
    change h x * deriv ((((labelDerivative H)^[j]) f) ∘ s) x =
      H (s x) ^ (3 : ℕ) * deriv (((labelDerivative H)^[j]) f) (s x)
    rw [hChain.deriv, hHeight x]
    ring

/-- The actual factor in front of the fourth closure derivative in D.2. -/
theorem frameOperator_eq_physicalSectionError {h H e s : ℝ → ℝ} {H₁ : ℝ}
    (hH : ContDiff ℝ ∞ H) (he : ContDiff ℝ ∞ e) (h₁ : H₁ ≠ 0)
    (hHeight : ∀ x, H (s x) = H₁ * h x)
    (hLabel : ∀ x, HasDerivAt s (H₁ ^ (3 : ℕ) * h x ^ (2 : ℕ)) x) (x : ℝ) :
    frameOperator h (e ∘ s) x = H₁ / H (s x) * (((labelDerivative H)^[4]) e) (s x) := by
  have hRatio : h x = H (s x) / H₁ := by
    rw [hHeight x, mul_comm, mul_div_cancel_right₀ _ h₁]
  rw [frameOperator_eq_heightRatio hRatio, frameDerivative_iterate_comp_label hH he hHeight hLabel]
  rfl

theorem frameDerivative_iterate_comp_label_of_le {h H f s : ℝ → ℝ} {H₁ : ℝ} {n : ℕ}
    (hH : ContDiff ℝ n H) (hf : ContDiff ℝ n f)
    (hHeight : ∀ x, H (s x) = H₁ * h x)
    (hLabel : ∀ x, HasDerivAt s (H₁ ^ (3 : ℕ) * h x ^ (2 : ℕ)) x) {j : ℕ} (hj : j ≤ n) :
    ((frameDerivative h)^[j]) (f ∘ s) = (((labelDerivative H)^[j]) f) ∘ s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih (by omega)]
    funext x
    have hReg : ContDiff ℝ 1 (((labelDerivative H)^[j]) f) :=
      (contDiff_iterate_labelDerivative_of_le hH hf (by omega : j ≤ n)).of_le
        (by exact_mod_cast (by omega : 1 ≤ n - j) : (1 : ℕ∞ω) ≤ ((n - j : ℕ) : ℕ∞ω))
    have hChain := ((hReg.differentiable one_ne_zero (s x)).hasDerivAt).comp x (hLabel x)
    change h x * deriv ((((labelDerivative H)^[j]) f) ∘ s) x =
      H (s x) ^ (3 : ℕ) * deriv (((labelDerivative H)^[j]) f) (s x)
    rw [hChain.deriv, hHeight x]
    ring

theorem frameOperator_eq_physicalSectionError_four {h H e s : ℝ → ℝ} {H₁ : ℝ}
    (hH : ContDiff ℝ 4 H) (he : ContDiff ℝ 4 e) (h₁ : H₁ ≠ 0)
    (hHeight : ∀ x, H (s x) = H₁ * h x)
    (hLabel : ∀ x, HasDerivAt s (H₁ ^ (3 : ℕ) * h x ^ (2 : ℕ)) x) (x : ℝ) :
    frameOperator h (e ∘ s) x = H₁ / H (s x) * (((labelDerivative H)^[4]) e) (s x) := by
  have hRatio : h x = H (s x) / H₁ := by
    rw [hHeight x, mul_comm, mul_div_cancel_right₀ _ h₁]
  rw [frameOperator_eq_heightRatio hRatio,
    frameDerivative_iterate_comp_label_of_le hH he hHeight hLabel le_rfl]
  rfl

/-- Subtracting two smooth fields on the common open interval commutes
with the fourth-order frame operator. -/
theorem frameOperator_sub_eq_of_eqOn {K : Set ℝ} {h a b loc : ℝ → ℝ} {x : ℝ}
    (hK : IsOpen K) (hx : x ∈ K) (hh : ContDiffAt ℝ 4 h x) (hn : h x ≠ 0)
    (ha : ContDiffAt ℝ 4 a x) (hb : ContDiffAt ℝ 4 b x)
    (hEq : EqOn (fun z => a z - b z) loc K) :
    frameOperator h a x - frameOperator h b x = frameOperator h loc x := by
  have he : (fun z => a z - b z) =ᶠ[𝓝 x] loc := by
    filter_upwards [hK.mem_nhds hx] with z hz
    exact hEq hz
  have hloc := (ha.sub hb).congr_of_eventuallyEq he.symm
  have hJet (j : ℕ) (hj : j ≤ 4) :
      iteratedDeriv j loc x = iteratedDeriv j a x - iteratedDeriv j b x := by
    rw [← he.iteratedDeriv_eq j]
    exact iteratedDeriv_fun_sub (ha.of_le (by exact_mod_cast hj)) (hb.of_le (by exact_mod_cast hj))
  rw [frameOperator_eq_at hh ha hn, frameOperator_eq_at hh hb hn, frameOperator_eq_at hh hloc hn,
    hJet 1 (by decide), hJet 2 (by decide), hJet 3 (by decide), hJet 4 (by decide)]
  ring

end

end DropFormation.Manuscript.AppD.Lemma02PhysicalFrame
