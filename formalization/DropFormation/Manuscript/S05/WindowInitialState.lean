import DropFormation.Manuscript.S05.WindowCutoffHolder
import DropFormation.Manuscript.S05.WindowCutoffWeights

/-!
# The initial value of the moving-window cutoff state

The spatial cutoff is supported where the dilation remains in the common
inner window. At the early initial face the ninth and tenth derivatives
of the original radius therefore determine the state and its derivative.
The eleventh derivative is only used in the mean value theorem.
-/

namespace DropFormation.Manuscript.S05.WindowInitialState

open Set
open scoped ContDiff Topology
open AppC.Lemma04CommutatorExtension (norm_sub_le_holder_of_bound_and_lipschitz)
open AppC.Lemma05Dilation (dilation dilation_pos)
open AppC.Lemma06Cutoff (localizedRadius_eventuallyEq)
open S06.Prop01HolderCalculus (HolderBound)
open WindowCutoffHolder (holder_cutoff_dilate)
open WindowCutoffWeights
open WindowTerminalDerivative (cutoffState spatialCutoff spatialCutoff_eq_zero)

theorem cutoffState_early_eq {t₀ h₀ s M : ℝ} {e : ℝ → ℝ} {b : ℝ → ℝ → ℝ}
    (hEarly : t₀ < h₀) (hInner : 2 * dilation e s < M / 2) :
    cutoffState (timeCutoff t₀ h₀) e M b s =
      fun y => spatialCutoff y * iteratedDeriv 9 (b s) (dilation e s * y) := by
  funext y
  simp only [cutoffState, timeCutoff_eq_one_early hEarly, one_mul]
  by_cases hy : |y| ≤ 2
  · have hScalePos := dilation_pos e s
    have hM : 0 < M := by linarith only [hScalePos, hInner]
    have hy' : |dilation e s * y| < M / 2 := by
      rw [abs_mul, abs_of_pos hScalePos]
      exact (mul_le_mul_of_nonneg_left hy hScalePos.le).trans_lt (by simpa only [mul_comm] using hInner)
    rw [Filter.EventuallyEq.iteratedDeriv_eq 9 (localizedRadius_eventuallyEq hM (b s) hy')]
  · simp only [spatialCutoff_eq_zero (le_of_lt (lt_of_not_ge hy)), zero_mul]

theorem deriv_cutoffState_early_eq {t₀ h₀ s M : ℝ} {e : ℝ → ℝ} {b : ℝ → ℝ → ℝ}
    (hEarly : t₀ < h₀) (hInner : 2 * dilation e s < M / 2)
    (hSmooth : ContDiff ℝ (10 : ℕ) (b s)) (y : ℝ) :
    deriv (cutoffState (timeCutoff t₀ h₀) e M b s) y =
      deriv spatialCutoff y * iteratedDeriv 9 (b s) (dilation e s * y) +
        dilation e s * (spatialCutoff y * iteratedDeriv 10 (b s) (dilation e s * y)) := by
  have hJet : HasDerivAt (iteratedDeriv 9 (b s))
      (iteratedDeriv 10 (b s) (dilation e s * y)) (dilation e s * y) := by
    rw [show iteratedDeriv 10 (b s) = deriv (iteratedDeriv 9 (b s)) from iteratedDeriv_succ]
    exact (hSmooth.differentiable_iteratedDeriv' 9 _).hasDerivAt
  have hCut : DifferentiableAt ℝ spatialCutoff y :=
    contDiff_spatialCutoff.differentiable (by simp) y
  have hProd :
      HasDerivAt (fun z => spatialCutoff z * iteratedDeriv 9 (b s) (dilation e s * z))
        (deriv spatialCutoff y * iteratedDeriv 9 (b s) (dilation e s * y) +
          spatialCutoff y * (iteratedDeriv 10 (b s) (dilation e s * y) * dilation e s)) y :=
    hCut.hasDerivAt.fun_mul (hJet.comp y (hasDerivAt_const_mul (dilation e s)))
  rw [cutoffState_early_eq hEarly hInner, hProd.deriv]
  ring

theorem abs_cutoffState_early_le {t₀ h₀ s M D : ℝ} {e : ℝ → ℝ} {b : ℝ → ℝ → ℝ}
    (hEarly : t₀ < h₀) (hInner : 2 * dilation e s < M / 2) (hD : 0 ≤ D)
    (hFace : ∀ x ∈ Icc (-M) M, |iteratedDeriv 9 (b s) x| ≤ D) (y : ℝ) :
    |cutoffState (timeCutoff t₀ h₀) e M b s y| ≤ D := by
  rw [cutoffState_early_eq hEarly hInner, abs_mul]
  by_cases hy : |y| ≤ 2
  · have hScalePos := dilation_pos e s
    have hy' : |dilation e s * y| ≤ M := by
      rw [abs_mul, abs_of_pos hScalePos]
      have h := mul_le_mul_of_nonneg_left hy hScalePos.le
      linarith only [h, hInner, hScalePos]
    have hCut : |spatialCutoff y| ≤ 1 := by
      rw [abs_of_nonneg (spatialCutoff_mem_Icc y).1]
      exact (spatialCutoff_mem_Icc y).2
    simpa only [one_mul] using
      mul_le_mul hCut (hFace _ (abs_le.mp hy')) (abs_nonneg _) zero_le_one
  · simp only [spatialCutoff_eq_zero (le_of_lt (lt_of_not_ge hy)), abs_zero, zero_mul]
    exact hD

private theorem spatialCutoff_of_outside (y : ℝ) (hy : y ∉ Icc (-2 : ℝ) 2) :
    spatialCutoff y = 0 :=
  spatialCutoff_eq_zero (le_of_not_ge fun h => hy (abs_le.mp h))

private theorem deriv_spatialCutoff_of_outside (y : ℝ) (hy : y ∉ Icc (-2 : ℝ) 2) :
    deriv spatialCutoff y = 0 := by
  have hNear : {z : ℝ | 2 < |z|} ∈ 𝓝 y :=
    (isOpen_lt continuous_const continuous_abs).mem_nhds
      (lt_of_not_ge fun h => hy (abs_le.mp h))
  have hEq : spatialCutoff =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) :=
    Filter.mem_of_superset hNear fun _ hz => spatialCutoff_eq_zero (le_of_lt hz)
  rw [hEq.deriv_eq, deriv_const]

private theorem deriv_spatialCutoff_holderBound {σ : ℝ} (hσ₀ : 0 < σ) (hσ₁ : σ < 1) :
    HolderBound univ σ (2 * spatialCutoffJetBound) (2 * spatialCutoffJetBound)
      (deriv spatialCutoff) := by
  let C := spatialCutoffJetBound
  have hC : 0 ≤ C := zero_le_one.trans one_le_spatialCutoffJetBound
  have hDouble : C ≤ 2 * C := by linarith only [hC]
  have hC₂ : 0 ≤ 2 * C := hC.trans hDouble
  have hSmooth : ContDiff ℝ 2 spatialCutoff := contDiff_spatialCutoff.of_le (by simp)
  have hSecond (x : ℝ) : ‖deriv (deriv spatialCutoff) x‖ ≤ C := by
    have h := abs_iteratedDeriv_spatialCutoff_le (j := 2) (by decide) x
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
    simpa only [Real.norm_eq_abs] using h
  have hLip (x y : ℝ) : |deriv spatialCutoff x - deriv spatialCutoff y| ≤ C * |x - y| := by
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le
        (s := (univ : Set ℝ)) (f := deriv spatialCutoff)
        (fun z _ => hSmooth.differentiable_deriv_two z) (fun z _ => hSecond z)
        convex_univ (mem_univ y) (mem_univ x)
  refine ⟨hC₂, hC₂, fun x _ => (abs_deriv_spatialCutoff_le x).trans hDouble, ?_⟩
  intro x _ y _
  have hSupComplex (z : ℝ) : ‖Complex.ofReal (deriv spatialCutoff z)‖ ≤ C := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using abs_deriv_spatialCutoff_le z
  have hLipComplex (a b : ℝ) :
      ‖Complex.ofReal (deriv spatialCutoff a) - Complex.ofReal (deriv spatialCutoff b)‖ ≤
        C * |a - b| := by
    simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] using hLip a b
  have hH :=
    norm_sub_le_holder_of_bound_and_lipschitz hσ₀.le hσ₁.le hC hSupComplex hLipComplex y x
  simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, max_eq_right hDouble] using hH

private theorem jet_holderBound {b : ℝ → ℝ} {j : ℕ} {scale L σ D : ℝ}
    (hσ₀ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hL : 1 ≤ L) (hScale : scale ≤ L)
    (hD : 0 ≤ D)
    (hDiff : ∀ x ∈ Icc (-(2 * scale)) (2 * scale), DifferentiableAt ℝ (iteratedDeriv j b) x)
    (hVal : ∀ x ∈ Icc (-(2 * scale)) (2 * scale), |iteratedDeriv j b x| ≤ D)
    (hNext : ∀ x ∈ Icc (-(2 * scale)) (2 * scale), |iteratedDeriv (j + 1) b x| ≤ D) :
    HolderBound (Icc (-(2 * scale)) (2 * scale)) σ (D * (4 * L)) (D * (4 * L))
      (iteratedDeriv j b) := by
  have hRadius : 1 ≤ 4 * L := by linarith only [hL]
  have hLip (x : ℝ) (hx : x ∈ Icc (-(2 * scale)) (2 * scale))
      (y : ℝ) (hy : y ∈ Icc (-(2 * scale)) (2 * scale)) :
      |iteratedDeriv j b y - iteratedDeriv j b x| ≤ D * |y - x| := by
    have hDerivBound (z : ℝ) (hz : z ∈ Icc (-(2 * scale)) (2 * scale)) :
        ‖deriv (iteratedDeriv j b) z‖ ≤ D := by
      simpa only [Real.norm_eq_abs, iteratedDeriv_succ] using hNext z hz
    simpa only [Real.norm_eq_abs] using
      Convex.norm_image_sub_le_of_norm_deriv_le hDiff hDerivBound (convex_Icc _ _) hx hy
  have hDiam (x : ℝ) (hx : x ∈ Icc (-(2 * scale)) (2 * scale))
      (y : ℝ) (hy : y ∈ Icc (-(2 * scale)) (2 * scale)) : |y - x| ≤ 4 * L := by
    rw [abs_le]
    exact ⟨by linarith only [hx.2, hy.1, hScale], by linarith only [hx.1, hy.2, hScale]⟩
  have hPower : (4 * L) ^ (1 - σ) ≤ 4 * L := by
    calc
      (4 * L) ^ (1 - σ) ≤ (4 * L) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hRadius (by linarith only [hσ₀])
      _ = 4 * L := Real.rpow_one _
  exact (HolderBound.of_lipschitz hσ₁ hσ₀ (zero_le_one.trans hRadius) hD hD hVal hLip hDiam).weaken
    (le_mul_of_one_le_right hD hRadius) (mul_le_mul_of_nonneg_left hPower hD)

/-- A fixed initial derivative bound for dilation at most `L`. -/
noncomputable def initialDerivativeConstant (L : ℝ) : ℝ :=
  16 * spatialCutoffJetBound * L ^ 2 * (1 + L)

theorem cutoffState_early_initial_bounds {t₀ h₀ M L σ BD u κ : ℝ}
    {e : ℝ → ℝ} {b : ℝ → ℝ → ℝ} (hEarly : t₀ < h₀)
    (hInner : 2 * dilation e (-(t₀ / h₀)) < M / 2) (hScale : dilation e (-(t₀ / h₀)) ≤ L)
    (hL : 1 ≤ L) (hσ₀ : 0 < σ) (hσ₁ : σ < 1) (hBD : 0 ≤ BD) (hu : 0 < u)
    (hSmooth : ContDiff ℝ (10 : ℕ) (b (-(t₀ / h₀))))
    (hDiff₁₀ : ∀ x ∈ Ioo (-M) M,
      DifferentiableAt ℝ (iteratedDeriv 10 (b (-(t₀ / h₀)))) x)
    (hFace : ∀ j : ℕ, 9 ≤ j → j ≤ 11 → ∀ x ∈ Icc (-M) M,
      |iteratedDeriv j (b (-(t₀ / h₀))) x| ≤ BD * u ^ κ) :
    let state := cutoffState (timeCutoff t₀ h₀) e M b (-(t₀ / h₀))
    let bound := initialDerivativeConstant L * (BD * u ^ κ)
    ContDiff ℝ 1 state ∧ HolderBound univ σ bound bound (deriv state) := by
  let s := -(t₀ / h₀)
  let scale := dilation e s
  let D := BD * u ^ κ
  let P := 2 * spatialCutoffJetBound
  have hScalePos : 0 < scale := dilation_pos e s
  have hD : 0 ≤ D := mul_nonneg hBD (Real.rpow_nonneg hu.le _)
  have hD₉ : Differentiable ℝ (iteratedDeriv 9 (b s)) := hSmooth.differentiable_iteratedDeriv' 9
  have hSmooth₉ : ContDiff ℝ 1 (iteratedDeriv 9 (b s)) := by
    refine contDiff_one_iff_deriv.mpr ⟨hD₉, ?_⟩
    rw [← iteratedDeriv_succ]
    exact hSmooth.continuous_iteratedDeriv' 10
  have hSubset : Icc (-(2 * scale)) (2 * scale) ⊆ Ioo (-M) M := by
    intro x hx
    have hMargin : 2 * scale < M / 2 := hInner
    exact ⟨by linarith only [hx.1, hMargin, hScalePos], by linarith only [hx.2, hMargin, hScalePos]⟩
  have hHere (j : ℕ) (hj₉ : 9 ≤ j) (hj₁₁ : j ≤ 11)
      (x : ℝ) (hx : x ∈ Icc (-(2 * scale)) (2 * scale)) : |iteratedDeriv j (b s) x| ≤ D :=
    hFace j hj₉ hj₁₁ x ⟨(hSubset hx).1.le, (hSubset hx).2.le⟩
  have hJet₉ := jet_holderBound hσ₀.le hσ₁.le hL hScale hD
    (fun x _ => hD₉ x) (hHere 9 (by decide) (by decide)) (hHere 10 (by decide) (by decide))
  have hJet₁₀ := jet_holderBound hσ₀.le hσ₁.le hL hScale hD
    (fun x hx => hDiff₁₀ x (hSubset hx))
    (hHere 10 (by decide) (by decide)) (hHere 11 (by decide) (by decide))
  have hFirst := holder_cutoff_dilate (by norm_num : (0 : ℝ) ≤ 2) hσ₀.le hScalePos hL hScale
    (le_refl (2 * scale)) (deriv_spatialCutoff_holderBound hσ₀ hσ₁) deriv_spatialCutoff_of_outside hJet₉
  have hSecond := holder_cutoff_dilate (by norm_num : (0 : ℝ) ≤ 2) hσ₀.le hScalePos hL hScale
    (le_refl (2 * scale)) (spatialCutoff_holderBound hσ₀ hσ₁) spatialCutoff_of_outside hJet₁₀
  have hPower : L ^ σ ≤ L := by
    calc
      L ^ σ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL hσ₁.le
      _ = L := Real.rpow_one L
  let B := 2 * P * (D * (4 * L) * L ^ σ)
  have hB : 0 ≤ B := hFirst.bound_nonneg
  have hP : 0 ≤ P := (spatialCutoff_holderBound hσ₀ hσ₁).bound_nonneg
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hCoefficient : B + |scale| * B ≤ initialDerivativeConstant L * D := by
    have hTerm : B ≤ 8 * P * L ^ 2 * D := by
      calc
        B ≤ 2 * P * (D * (4 * L) * L) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hPower (mul_nonneg hD (mul_nonneg (by norm_num) hL₀)))
            (mul_nonneg (by norm_num) hP)
        _ = 8 * P * L ^ 2 * D := by ring
    calc
      B + |scale| * B ≤ B + L * B := by
        rw [abs_of_pos hScalePos]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hScale hB)
      _ = (1 + L) * B := by ring
      _ ≤ (1 + L) * (8 * P * L ^ 2 * D) :=
        mul_le_mul_of_nonneg_left hTerm (add_nonneg zero_le_one hL₀)
      _ = initialDerivativeConstant L * D := by unfold initialDerivativeConstant P; ring
  change ContDiff ℝ 1 (cutoffState (timeCutoff t₀ h₀) e M b s) ∧
    HolderBound univ σ (initialDerivativeConstant L * D) (initialDerivativeConstant L * D)
      (deriv (cutoffState (timeCutoff t₀ h₀) e M b s))
  constructor
  · rw [cutoffState_early_eq hEarly hInner]
    have hCut : ContDiff ℝ 1 spatialCutoff := contDiff_spatialCutoff.of_le (by simp)
    exact hCut.mul (hSmooth₉.comp (contDiff_const.mul contDiff_id))
  · apply ((hFirst.add_same (hSecond.scale scale)).weaken hCoefficient hCoefficient).congr
    intro y _
    exact (deriv_cutoffState_early_eq hEarly hInner hSmooth y).symm

/-- The late initial state vanishes on the whole line because the time
cutoff is zero on the initial face. -/
theorem cutoffState_late_eq_zero {t₀ h₀ M : ℝ} {e : ℝ → ℝ} {b : ℝ → ℝ → ℝ}
    (hLate : h₀ ≤ t₀) :
    cutoffState (timeCutoff t₀ h₀) e M b (-1) = fun _ => 0 := by
  funext y
  simp only [cutoffState, timeCutoff_at_neg_one_late hLate, zero_mul]

theorem cutoffState_late_initial_bounds {t₀ h₀ M σ : ℝ} {e : ℝ → ℝ} {b : ℝ → ℝ → ℝ}
    (hLate : h₀ ≤ t₀) :
    let state := cutoffState (timeCutoff t₀ h₀) e M b (-1)
    ContDiff ℝ 1 state ∧ HolderBound univ σ 0 0 (deriv state) := by
  dsimp only
  rw [cutoffState_late_eq_zero hLate]
  refine ⟨contDiff_const, ?_⟩
  have hDerivative : deriv (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    funext y
    exact deriv_const y 0
  rw [hDerivative]
  simpa only [abs_zero] using (HolderBound.constant (D := univ) (α := σ) (0 : ℝ))

end DropFormation.Manuscript.S05.WindowInitialState
