import DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# The normalized window energy inequality

Appendix B's last absorption and window estimates, with the exact normalized
energy used in Lemma F.3. The screened defect and the first-order comparison
gradient estimate enter as separate premises.
-/

namespace DropFormation.Manuscript.AppB.WindowEnergy

open Set MeasureTheory
open DropFormation.Manuscript.AppF.Lemma03WindowEnergyForm
open scoped BigOperators ENNReal

noncomputable section

/-- Absorption of the weight derivative term in the strain inequality. -/
theorem strainEnergy_le_of_weakBound {I J C₀ C₁ μ : ℝ}
    (hI : 0 ≤ I) (hJ : 0 ≤ J) (hC₁ : 0 ≤ C₁) (hμ : C₀ * μ ≤ 1)
    (hweak : 2 * I ≤ C₀ * μ * I + C₁ * Real.sqrt (I * J)) :
    I ≤ C₁ ^ 2 * J := by
  have hAbsorb : I ≤ C₁ * Real.sqrt (I * J) :=
    le_of_sub_nonneg (by nlinarith only [hweak, mul_le_mul_of_nonneg_right hμ hI])
  by_contra! h
  have hpos : 0 < I := lt_of_le_of_lt (by positivity) h
  have hsq : I ^ 2 ≤ C₁ ^ 2 * (I * J) := by
    have hLe := (sq_le_sq₀ hI (by positivity : 0 ≤ C₁ * Real.sqrt (I * J))).mpr hAbsorb
    rwa [mul_pow, Real.sq_sqrt (mul_nonneg hI hJ)] at hLe
  nlinarith only [hsq, mul_lt_mul_of_pos_right h hpos]

/-- The axial strain of the leading comparison field. -/
def axialStrain (b : ℝ → ℝ) (T z : ℝ) : ℝ :=
  (T - b z) / (3 * (b z) ^ 2)

theorem hasDerivAt_axialStrain {b : ℝ → ℝ} {T z : ℝ}
    (h : DifferentiableAt ℝ b z) (hb : b z ≠ 0) :
    HasDerivAt (axialStrain b T)
      (deriv b z * (1 - 2 * (T / b z)) / (3 * (b z) ^ 2)) z := by
  have hden : 3 * b z ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hb)
  have hh := ((hasDerivAt_const z T).fun_sub h.hasDerivAt).fun_div
    ((h.hasDerivAt.pow 2).const_mul 3) hden
  change HasDerivAt (axialStrain b T) _ z at hh
  convert hh using 1
  simp only [Pi.pow_apply]
  field_simp [hb]
  ring

private theorem one_add_abs_tension_bound {b : ℝ → ℝ} {T z : ℝ}
    (hb : b z ∈ Icc (1 / 2) 2) : 1 + |T / b z| ≤ 1 + 2 * |T| := by
  have hb0 : 0 < b z := lt_of_lt_of_le (by norm_num) hb.1
  rw [abs_div, abs_of_pos hb0]
  apply add_le_add le_rfl
  exact (div_le_iff₀ hb0).2 (by nlinarith only [mul_le_mul_of_nonneg_right hb.1 (abs_nonneg T)])

private theorem term_le_localSize {b : ℝ → ℝ} {T M z : ℝ}
    (hband : ∀ x, |x| < M → b x ∈ Icc (1 / 2) 2)
    (hs : ∀ x, gradedSize b x ≤ 1) (hz : |z| < M) :
    (1 + |T / b z|) * gradedSize b z ≤ localSize b T M := by
  unfold localSize
  have hMem : (1 + |T / b z|) * gradedSize b z ∈
      {r | ∃ x, |x| < M ∧ r = (1 + |T / b x|) * gradedSize b x} := ⟨z, hz, rfl⟩
  apply le_csSup _ hMem
  refine ⟨1 + 2 * |T|, ?_⟩
  rintro r ⟨x, hx, rfl⟩
  exact (mul_le_mul_of_nonneg_left (hs x) (by positivity)).trans
    (by simpa only [mul_one] using one_add_abs_tension_bound (T := T) (hband x hx))

/-- The variation of the cylinder strain is at most three times the window
radius times its first-order envelope. -/
theorem abs_axialStrain_sub_center_le {b : ℝ → ℝ} {T M z : ℝ} (hM : 0 < M)
    (hdiff : Differentiable ℝ b)
    (hband : ∀ x, |x| < M → b x ∈ Icc (1 / 2) 2)
    (hs : ∀ x, gradedSize b x ≤ 1) (hz : |z| < M) :
    |axialStrain b T z - axialStrain b T 0| ≤ 3 * M * localSize b T M := by
  have hzero : |(0 : ℝ)| < M := by simpa using hM
  have hΨ : 0 ≤ localSize b T M :=
    (mul_nonneg (by positivity) (gradedSize_nonneg _ _)).trans
      (term_le_localSize (T := T) hband hs hzero)
  have hderiv (x : ℝ) (hx : x ∈ Ioo (-M) M) :
      HasDerivAt (axialStrain b T)
        (deriv b x * (1 - 2 * (T / b x)) / (3 * (b x) ^ 2)) x := by
    have hb := (hband x (abs_lt.mpr hx)).1
    exact hasDerivAt_axialStrain (hdiff x) (ne_of_gt (show 0 < b x by linarith))
  have hbound (x : ℝ) (hx : x ∈ Ioo (-M) M) :
      ‖deriv (axialStrain b T) x‖ ≤ 3 * localSize b T M := by
    have hb := (hband x (abs_lt.mpr hx)).1
    have hden : 3 / 4 ≤ 3 * b x ^ 2 := by nlinarith [sq_nonneg (b x - 1/2)]
    have hderivle : |deriv b x| ≤ gradedSize b x := by
      have h := le_max_left |jet b 1 x| (max (Real.sqrt |jet b 2 x|)
        (max (Real.sqrt |jet b 3 x|) (Real.sqrt |jet b 4 x|)))
      change |jet b 1 x| ≤ gradedSize b x at h
      simpa only [jet, Nat.sub_self, pow_zero, iteratedDeriv_one, one_mul] using h
    have hθ : |1 - 2 * (T / b x)| ≤ 2 * (1 + |T / b x|) := by
      have h := abs_sub_le (1 : ℝ) 0 (2 * (T / b x))
      simp only [sub_zero, zero_sub, abs_neg, abs_one, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at h
      exact h.trans (by linarith)
    have hxsize : 0 ≤ gradedSize b x := gradedSize_nonneg _ _
    rw [(hderiv x hx).deriv, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 3 * b x ^ 2)]
    calc
      _ ≤ gradedSize b x * (2 * (1 + |T / b x|)) / (3 / 4) := by gcongr
      _ ≤ 3 * ((1 + |T / b x|) * gradedSize b x) := by
        nlinarith only [mul_nonneg (show 0 ≤ 1 + |T / b x| by positivity) (gradedSize_nonneg b x)]
      _ ≤ 3 * localSize b T M :=
        mul_le_mul_of_nonneg_left (term_le_localSize hband hs (abs_lt.mpr hx)) (by norm_num)
  have h := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x hx => (hderiv x hx).differentiableAt) hbound (convex_Ioo (-M) M)
    (abs_lt.mp hzero) (abs_lt.mp hz)
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
  exact h.trans (calc
    3 * localSize b T M * |z| ≤ 3 * localSize b T M * M := by gcongr
    _ = 3 * M * localSize b T M := by ring)

/-- Pull the window into the coordinate box of half-widths two, two and M. -/
theorem volume_windowDomain_le {b : ℝ → ℝ} {M : ℝ}
    (hband : ∀ x, |x| < M → b x ∈ Icc (1 / 2) 2) :
    volume (windowDomain b M) ≤ ENNReal.ofReal (32 * M) := by
  let a : Fin 3 → ℝ := ![-2, -2, -M]
  let d : Fin 3 → ℝ := ![2, 2, M]
  have hsub : windowDomain b M ⊆
      (fun x : Cartesian => WithLp.ofLp x) ⁻¹' Icc a d := by
    intro x hx
    change |x 2| < M ∧ x 0 ^ 2 + x 1 ^ 2 < b (x 2) ^ 2 at hx
    have hb := hband (x 2) hx.1
    have hsq : b (x 2) ^ 2 ≤ 4 := by
      have h := (sq_le_sq₀ (show 0 ≤ b (x 2) by linarith [hb.1])
          (by norm_num : (0 : ℝ) ≤ 2)).mpr hb.2
      norm_num at h ⊢
      exact h
    have h0 : |x 0| ≤ 2 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
      rw [sq_abs]
      nlinarith [sq_nonneg (x 1)]
    have h1 : |x 1| ≤ 2 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)).mp
      rw [sq_abs]
      nlinarith [sq_nonneg (x 0)]
    have h2 := abs_le.mp hx.1.le
    change a ≤ WithLp.ofLp x ∧ WithLp.ofLp x ≤ d
    constructor <;> intro i <;> fin_cases i
    · exact (abs_le.mp h0).1
    · exact (abs_le.mp h1).1
    · exact h2.1
    · exact (abs_le.mp h0).2
    · exact (abs_le.mp h1).2
    · exact h2.2
  calc
    _ ≤ volume ((fun x : Cartesian => WithLp.ofLp x) ⁻¹' Icc a d) := measure_mono hsub
    _ = volume (Icc a d) := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
      (show MeasurableSet (Icc a d) from measurableSet_Icc).nullMeasurableSet
    _ = ENNReal.ofReal (32 * M) := by
      rw [Real.volume_Icc_pi, Fin.prod_univ_three]
      change ENNReal.ofReal ((2 : ℝ) - -2) * ENNReal.ofReal ((2 : ℝ) - -2) *
        ENNReal.ofReal (M - -M) = _
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2 - -2),
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ (2 - -2) * (2 - -2))]
      congr 1
      ring

/-- In the matrix notation the derivative direction is the first index. -/
abbrev FrameMatrix := Fin 3 → Fin 3 → ℝ

/-- Squared Frobenius norm of a frame gradient. -/
def matrixEnergy (A : FrameMatrix) : ℝ :=
  ∑ j : Fin 3, ∑ i : Fin 3, (A j i) ^ 2

theorem matrixEnergy_nonneg (A : FrameMatrix) : 0 ≤ matrixEnergy A := by
  unfold matrixEnergy
  positivity

/-- The Cartesian gradient of the stretching velocity. -/
def stretchMatrix (e : ℝ) : FrameMatrix :=
  fun j i => if i = j then (if i = 2 then e else -(e / 2)) else 0

theorem matrixEnergy_stretch_sub (a b : ℝ) :
    matrixEnergy (stretchMatrix a - stretchMatrix b) = (3 / 2) * (a - b) ^ 2 := by
  simp [matrixEnergy, stretchMatrix, Fin.sum_univ_three]
  ring

theorem matrixEnergy_sum_three_le (A B C : FrameMatrix) :
    matrixEnergy (A + B + C) ≤ 3 * (matrixEnergy A + matrixEnergy B + matrixEnergy C) := by
  unfold matrixEnergy
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
  simp only [Pi.add_apply]
  nlinarith only [sq_nonneg (A j i - B j i), sq_nonneg (A j i - C j i), sq_nonneg (B j i - C j i)]

/-- Derivative of the velocity restricted to the window, in Cartesian coordinates. -/
def windowGradient (b : ℝ → ℝ) (u : Cartesian → Cartesian) (M : ℝ)
    (x : Cartesian) : FrameMatrix :=
  fun j i => ((fderivWithin ℝ u (windowDomain b M) x) (EuclideanSpace.single j 1)) i

/-- Window energy of the difference between the exact and comparison gradients. -/
def defectEnergy (b : ℝ → ℝ) (u : Cartesian → Cartesian) (M : ℝ)
    (A : Cartesian → FrameMatrix) : ℝ≥0∞ :=
  ∫⁻ x in windowDomain b M, ENNReal.ofReal (matrixEnergy (windowGradient b u M x - A x))

private theorem measurableSet_windowDomain {b : ℝ → ℝ} (hb : Continuous b) (M : ℝ) :
    MeasurableSet (windowDomain b M) := by
  change MeasurableSet
    ({x : Cartesian | |x 2| < M} ∩ {x : Cartesian | x 0 ^ 2 + x 1 ^ 2 < b (x 2) ^ 2})
  exact (measurableSet_lt (by fun_prop) measurable_const).inter
    (measurableSet_lt (by fun_prop) (by fun_prop))

/-- The normalized version of the first-order gradient bound follows
from the pointwise bound with the local radius retained on the left. -/
theorem comparisonGradient_le_of_scaled
    {b : ℝ → ℝ} {T M K : ℝ} (A : Cartesian → FrameMatrix)
    (hK : 0 ≤ K)
    (hband : ∀ z, |z| < M → b z ∈ Icc (1 / 2) 2)
    (hs : ∀ z, gradedSize b z ≤ 1)
    (hscaled : ∀ x ∈ windowDomain b M,
      b (x 2) ^ 2 * matrixEnergy (A x - stretchMatrix (axialStrain b T (x 2))) ≤
        K * ((1 + |T / b (x 2)|) * gradedSize b (x 2)) ^ 2) :
    ∀ x ∈ windowDomain b M,
      matrixEnergy (A x - stretchMatrix (axialStrain b T (x 2))) ≤
        (4 * K) * localSize b T M ^ 2 := by
  intro x hx
  have hz : |x 2| < M := hx.1
  have hlo := (hband (x 2) hz).1
  have hb : (1 / 4 : ℝ) ≤ b (x 2) ^ 2 := by
    nlinarith [sq_nonneg (b (x 2) - 1 / 2)]
  have hterm := term_le_localSize (T := T) hband hs hz
  have hterm₀ : 0 ≤ (1 + |T / b (x 2)|) * gradedSize b (x 2) :=
    mul_nonneg (by positivity) (gradedSize_nonneg _ _)
  have hterm₂ := (sq_le_sq₀ hterm₀ (hterm₀.trans hterm)).mpr hterm
  have henergy := (mul_le_mul_of_nonneg_right hb
    (matrixEnergy_nonneg (A x - stretchMatrix (axialStrain b T (x 2))))).trans (hscaled x hx)
  nlinarith only [henergy, mul_le_mul_of_nonneg_left hterm₂ hK]

/-- Conclude the Appendix B estimate with the exact normalized quantities of F.3.
The premises are the integrated screened defect estimate and the pointwise
gradient estimate of the cubic comparison field. -/
theorem windowEnergy_le_of_screenedComparison
    {b : ℝ → ℝ} {T M μ K₀ K₁ : ℝ} {u : Cartesian → Cartesian}
    (A : Cartesian → FrameMatrix) (hM : 1 ≤ M) (hμ : 0 < μ)
    (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁) (hdiff : Differentiable ℝ b)
    (hband : ∀ x, |x| < M → b x ∈ Icc (1 / 2) 2)
    (hs : ∀ x, gradedSize b x ≤ 1)
    (hscreen : defectEnergy b u M A ≤ ENNReal.ofReal
      (K₀ * ((M + 3) * μ⁻¹ * screenedSize b T μ M ^ 2)))
    (hcomparison : ∀ x ∈ windowDomain b M,
      matrixEnergy (A x - stretchMatrix (axialStrain b T (x 2))) ≤ K₁ * localSize b T M ^ 2) :
    windowEnergy b T u M ≤ ENNReal.ofReal
      (max (3 * K₀) (96 * (K₁ + 14)) *
        (M ^ 3 * localSize b T M ^ 2 + (M + 3) * μ⁻¹ * screenedSize b T μ M ^ 2)) := by
  let Ψ := localSize b T M
  let ℰ := screenedSize b T μ M
  let V := windowDomain b M
  let bound := 3 * (K₁ + 14) * M ^ 2 * Ψ ^ 2
  have hMpos : 0 < M := by linarith
  have hzero : |(0 : ℝ)| < M := by simpa using hMpos
  have hΨ : 0 ≤ Ψ := (mul_nonneg (by positivity) (gradedSize_nonneg _ _)).trans
    (term_le_localSize (T := T) hband hs hzero)
  have hbound : 0 ≤ bound := by dsimp [bound]; positivity
  have hdom : MeasurableSet V := measurableSet_windowDomain hdiff.continuous _
  have hdensity (x : Cartesian) (hx : x ∈ V) :
      matrixEnergy (windowGradient b u M x - stretchMatrix (axialStrain b T 0)) ≤
        3 * matrixEnergy (windowGradient b u M x - A x) + bound := by
    have hz : |x 2| < M := hx.1
    have hq := abs_axialStrain_sub_center_le hMpos hdiff hband hs hz (T := T)
    have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 3 * M * Ψ)).mpr hq
    rw [sq_abs] at hsq
    have hstrain :
        matrixEnergy (stretchMatrix (axialStrain b T (x 2)) - stretchMatrix (axialStrain b T 0))
          ≤ 14 * M ^ 2 * Ψ ^ 2 := by
      rw [matrixEnergy_stretch_sub]
      nlinarith only [hsq, mul_nonneg (sq_nonneg M) (sq_nonneg Ψ)]
    have hcomparison' : matrixEnergy (A x - stretchMatrix (axialStrain b T (x 2))) ≤
        K₁ * M ^ 2 * Ψ ^ 2 := (hcomparison x hx).trans (by
      have hM2 : 1 ≤ M ^ 2 := by nlinarith [sq_nonneg (M - 1)]
      nlinarith only [mul_le_mul_of_nonneg_right hM2 (mul_nonneg hK₁ (sq_nonneg Ψ))])
    let q := stretchMatrix (axialStrain b T (x 2))
    let q₀ := stretchMatrix (axialStrain b T 0)
    have hid : (windowGradient b u M x - A x) + (A x - q) + (q - q₀) =
        windowGradient b u M x - q₀ := by abel
    have h := matrixEnergy_sum_three_le (windowGradient b u M x - A x) (A x - q) (q - q₀)
    rw [hid] at h
    dsimp [q, q₀] at h
    dsimp [bound]
    nlinarith only [h, hcomparison', hstrain]
  have hInt :
      windowEnergy b T u M ≤ 3 * defectEnergy b u M A + ENNReal.ofReal bound * volume V := by
    change (∫⁻ x in V, ENNReal.ofReal
      (matrixEnergy (windowGradient b u M x - stretchMatrix (axialStrain b T 0)))) ≤ _
    calc
      _ ≤ ∫⁻ x in V, 3 * ENNReal.ofReal (matrixEnergy (windowGradient b u M x - A x)) +
          ENNReal.ofReal bound := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hdom] with x hx
        refine (ENNReal.ofReal_le_ofReal (hdensity x hx)).trans ?_
        rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) (matrixEnergy_nonneg _)) hbound,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat]
      _ = _ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const_mul' _ _ (by simp),
          lintegral_const, Measure.restrict_apply_univ]
        rfl
  have hscreen0 : 0 ≤ K₀ * ((M + 3) * μ⁻¹ * ℰ ^ 2) := by positivity
  have hvol := volume_windowDomain_le hband
  calc
    _ ≤ 3 * ENNReal.ofReal (K₀ * ((M + 3) * μ⁻¹ * ℰ ^ 2)) +
        ENNReal.ofReal bound * ENNReal.ofReal (32 * M) :=
      hInt.trans (add_le_add (by gcongr) (by gcongr))
    _ = ENNReal.ofReal
        (3 * (K₀ * ((M + 3) * μ⁻¹ * ℰ ^ 2)) + bound * (32 * M)) := by
      rw [ENNReal.ofReal_add (mul_nonneg (by norm_num) hscreen0) (mul_nonneg hbound (by positivity)),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_mul hbound]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hp := mul_le_mul_of_nonneg_right (le_max_left (3 * K₀) (96 * (K₁ + 14)))
        (show 0 ≤ (M + 3) * μ⁻¹ * ℰ ^ 2 by positivity)
      have hq := mul_le_mul_of_nonneg_right (le_max_right (3 * K₀) (96 * (K₁ + 14)))
        (show 0 ≤ M ^ 3 * Ψ ^ 2 by positivity)
      dsimp [bound]
      nlinarith only [hp, hq]

/-- Supply the normalized F.3 energy premise from the two Appendix B
comparison estimates. The cutoff smallness is passed on to those estimates. -/
theorem windowEnergyEstimate_of_screenedComparison
    {b : ℝ → ℝ} {T M μ K₀ K₁ : ℝ} {u : Cartesian → Cartesian}
    (hM : 1 ≤ M) (hμ : 0 < μ) (hK₀ : 0 ≤ K₀) (hK₁ : 0 ≤ K₁)
    (hdiff : Differentiable ℝ b)
    (hcomparison :
      (∀ x, |x| < M → b x ∈ Icc (1 / 2) 2) →
      (∀ x, gradedSize b x ≤ 1) →
      (∀ x, 4 * |jet b 1 x| ≤ μ ∧ 4 * |jet b 2 x| ≤ μ) →
      ∃ A : Cartesian → FrameMatrix,
        defectEnergy b u M A ≤ ENNReal.ofReal
          (K₀ * ((M + 3) * μ⁻¹ * screenedSize b T μ M ^ 2)) ∧
        ∀ x ∈ windowDomain b M,
          matrixEnergy (A x - stretchMatrix (axialStrain b T (x 2))) ≤ K₁ * localSize b T M ^ 2) :
    WindowEnergyEstimate b T u M μ (max (3 * K₀) (96 * (K₁ + 14))) := by
  intro hband hs hsmall
  obtain ⟨A, hscreen, hpoint⟩ := hcomparison hband hs hsmall
  exact windowEnergy_le_of_screenedComparison A hM hμ hK₀ hK₁ hdiff hband hs hscreen hpoint

end

end DropFormation.Manuscript.AppB.WindowEnergy
