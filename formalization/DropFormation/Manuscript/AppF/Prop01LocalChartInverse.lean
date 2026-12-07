import DropFormation.Manuscript.AppF.Prop01ParametricJets
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Inverse jets up to the initial neck endpoints

A smooth cutoff extends the positive derivative from a collar of the
closed neck by blending it with the constant derivative one. The
primitive agrees with the actual forward chart on the whole collar.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.JointSpatialJets

open Set MeasureTheory Metric
open scoped Topology

variable {A : Type*} [TopologicalSpace A] {n : ℕ}

private theorem spatial_function {g : ℝ → ℝ} (hg : ContDiff ℝ n g) :
    JointSpatialJets n (fun (_ : A) x => g x) :=
  ⟨fun _ => hg, fun j hj =>
    (hg.continuous_iteratedDeriv j (by exact_mod_cast hj)).comp continuous_snd⟩

private theorem hasDerivAt_spatial_primitive {D : ℝ → ℝ} (hD : Continuous D) (b x : ℝ) :
    HasDerivAt (fun y => b + ∫ t in (0 : ℝ)..y, D t) (D x) x :=
  (intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable 0 x)
    (hD.stronglyMeasurableAtFilter volume (𝓝 x)) hD.continuousAt).const_add _

private theorem of_primitive {D : A → ℝ → ℝ} {b : A → ℝ}
    (hD : JointSpatialJets n D) (hb : Continuous b) :
    JointSpatialJets (n + 1) (fun a x => b a + ∫ t in (0 : ℝ)..x, D a t) := by
  have hInt : Continuous (fun p : A × ℝ => ∫ t in (0 : ℝ)..p.2, D p.1 t) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume) hD.continuous
  have hDeriv (a : A) (x : ℝ) := hasDerivAt_spatial_primitive (hD.slices a).continuous (b a) x
  apply of_deriv ((hb.comp continuous_fst).add hInt) (fun a x => (hDeriv a x).differentiableAt)
  have hEq : (fun a => _root_.deriv (fun y => b a + ∫ t in (0 : ℝ)..y, D a t)) = D := by
    funext a x
    exact (hDeriv a x).deriv
  rwa [hEq]

private theorem surjective_of_deriv_lower {g : ℝ → ℝ} (hg : Differentiable ℝ g)
    {c : ℝ} (hc : 0 < c) (hLower : ∀ x, c ≤ _root_.deriv g x) : Function.Surjective g := by
  intro y
  let R := (|y - g 0| + 1) / c
  have hR : 0 < R := div_pos (by positivity) hc
  have hR₀ : c * R = |y - g 0| + 1 := by
    rw [mul_comm, div_mul_cancel₀ _ hc.ne']
  have hSec (x z : ℝ) (hxz : x ≤ z) : c * (z - x) ≤ g z - g x :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).mul_sub_le_image_sub_of_le_deriv
      hg.continuous.continuousOn hg.differentiableOn (fun t _ => hLower t)
      x (mem_univ x) z (mem_univ z) hxz
  have hLeft : g (-R) ≤ y := by
    have h := hSec (-R) 0 (neg_nonpos.mpr hR.le)
    rw [zero_sub, neg_neg, hR₀] at h
    linarith only [h, neg_le_abs (y - g 0)]
  have hRight : y ≤ g R := by
    have h := hSec 0 R hR.le
    rw [sub_zero, hR₀] at h
    linarith only [h, le_abs_self (y - g 0)]
  obtain ⟨x, _, hx⟩ := intermediate_value_Icc (show -R ≤ R by linarith)
    hg.continuous.continuousOn (show y ∈ Icc (g (-R)) (g R) from ⟨hLeft, hRight⟩)
  exact ⟨x, hx⟩

/-- A family of spatial charts with positive derivative on a fixed
collar extends to a family of order isomorphisms agreeing there. Both
families of jets are joint through the original spatial order. -/
theorem exists_orderIso_extension {f : A → ℝ → ℝ} (hf : JointSpatialJets (n + 1) f)
    (ψ : ContDiffBump (0 : ℝ)) {c : ℝ} (hc : 0 < c) (hc₁ : c ≤ 1)
    (hDerivative : ∀ a x, |x| < ψ.rOut → c ≤ _root_.deriv (f a) x) :
    ∃ e : A → ℝ ≃o ℝ,
      JointSpatialJets (n + 1) (fun a x => e a x) ∧
      JointSpatialJets (n + 1) (fun a x => (e a).symm x) ∧
      ∀ a x, |x| ≤ ψ.rIn → e a x = f a x := by
  let D : A → ℝ → ℝ := fun a x => (1 - ψ x) + ψ x * _root_.deriv (f a) x
  let F : A → ℝ → ℝ := fun a x => f a 0 + ∫ t in (0 : ℝ)..x, D a t
  have hψ : JointSpatialJets n (fun (_ : A) x => ψ x) := spatial_function ψ.contDiff
  have hD : JointSpatialJets n D := by
    simpa only [sub_eq_add_neg, D] using
      ((constant_in_space (continuous_const (y := (1 : ℝ)))).add hψ.neg).add (hψ.mul hf.deriv)
  have hF : JointSpatialJets (n + 1) F := of_primitive hD
    (hf.continuous.comp (continuous_id.prodMk continuous_const))
  have hD_lower (a : A) (x : ℝ) : c ≤ D a x := by
    have hψ₀ : 0 ≤ ψ x := ψ.nonneg
    have hψ₁ : ψ x ≤ 1 := ψ.le_one
    by_cases hx : |x| < ψ.rOut
    · have hd := hDerivative a x hx
      change c ≤ (1 - ψ x) + ψ x * _root_.deriv (f a) x
      calc
        c = (1 - ψ x) * c + ψ x * c := by ring
        _ ≤ _ := add_le_add
          (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hc₁ (sub_nonneg.mpr hψ₁))
          (mul_le_mul_of_nonneg_left hd hψ₀)
    · have hZero : ψ x = 0 := ψ.zero_of_le_dist (by
        simpa only [dist_zero_right, Real.norm_eq_abs] using le_of_not_gt hx)
      simpa only [D, hZero, sub_zero, zero_mul, add_zero] using hc₁
  have hFor (a : A) (x : ℝ) : HasDerivAt (F a) (D a x) x :=
    hasDerivAt_spatial_primitive (hD.slices a).continuous (f a 0) x
  have hFD (a : A) (x : ℝ) : c ≤ _root_.deriv (F a) x := by
    rw [(hFor a x).deriv]
    exact hD_lower a x
  let e (a : A) : ℝ ≃o ℝ := StrictMono.orderIsoOfSurjective (F a)
    (strictMono_of_deriv_pos (fun x => hc.trans_le (hFD a x)))
    (surjective_of_deriv_lower (fun x => (hFor a x).differentiableAt) hc (hFD a))
  refine ⟨e, hF, hF.orderIso_symm (e := e) (fun a x => (hc.trans_le (hFD a x)).ne'), ?_⟩
  intro a x hx
  have hr : 0 ≤ ψ.rIn := ψ.rIn_pos.le
  have hSub : uIcc (0 : ℝ) x ⊆ Icc (-ψ.rIn) ψ.rIn :=
    uIcc_subset_Icc ⟨neg_nonpos.mpr hr, hr⟩ (abs_le.mp hx)
  have hIntegrand (t : ℝ) (ht : t ∈ uIcc (0 : ℝ) x) : D a t = _root_.deriv (f a) t := by
    have htB : t ∈ closedBall (0 : ℝ) ψ.rIn := by
      simpa only [mem_closedBall, dist_zero_right, Real.norm_eq_abs] using abs_le.mpr (hSub ht)
    simp only [D, ψ.one_of_mem_closedBall htB, sub_self, one_mul, zero_add]
  have hfd : ContDiff ℝ 1 (f a) := (hf.slices a).of_le (by simp)
  have hDcont : Continuous (_root_.deriv (f a)) := hfd.continuous_deriv le_rfl
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => (hfd.differentiable one_ne_zero t).hasDerivAt) (hDcont.intervalIntegrable 0 x)
  change f a 0 + (∫ t in (0 : ℝ)..x, D a t) = f a x
  rw [intervalIntegral.integral_congr hIntegrand, hInt]
  ring

end DropFormation.Manuscript.AppF.JointSpatialJets
