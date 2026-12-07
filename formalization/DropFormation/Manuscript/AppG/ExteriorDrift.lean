import DropFormation.Manuscript.S07.Prop01AxialTranslationOrbit
import DropFormation.Manuscript.AppG.ExteriorAbsorption
import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# Removing the constant axial drift in Appendix G

The shift based at the final time has velocity equal to the constant part
of the axial drift. Its derivative cancels that part of the transported
graph equation. A scalar time cutoff then supplies zero data for the
frozen linear problem.
-/

namespace DropFormation.Manuscript.AppG.ExteriorDrift

open Filter MeasureTheory Set
open S07.Prop01AxialDerivative S07.Prop01AxialTranslation
  S07.Prop01AxialTranslationContinuity S07.Prop01AxialTranslationOrbit
open scoped BigOperators ContDiff Topology

noncomputable section

abbrev X0 (L α : ℝ) := LittleHolder L 2 α
abbrev X1 (L α : ℝ) := LittleHolder L 3 α

/-- The translation at time `s`, with no translation at the final time `t`. -/
def driftShift (d₀ : ℝ → ℝ) (t s : ℝ) : ℝ := -(∫ v in s..t, d₀ v)

@[simp] theorem driftShift_final (d₀ : ℝ → ℝ) (t : ℝ) : driftShift d₀ t t = 0 := by
  simp [driftShift]

/-- Differentiating the lower limit of the shift integral gives positive `d₀(s)`. -/
theorem hasDerivAt_driftShift {d₀ : ℝ → ℝ} {s t : ℝ}
    (hI : IntervalIntegrable d₀ volume s t) (hM : StronglyMeasurableAtFilter d₀ (𝓝 s))
    (hC : ContinuousAt d₀ s) : HasDerivAt (driftShift d₀ t) (d₀ s) s := by
  change HasDerivAt (fun r : ℝ => -(∫ v in r..t, d₀ v)) (d₀ s) s
  simpa only [neg_neg] using (intervalIntegral.integral_hasDerivAt_left hI hM hC).fun_neg

private theorem tendsto_moving_translate {L α : ℝ} {k : ℕ} {ι : Type*} {l : Filter ι}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {u : ι → LittleHolder L k α} {b : ι → ℝ} {v : LittleHolder L k α} {a : ℝ}
    (hu : Tendsto u l (𝓝 v)) (hb : Tendsto b l (𝓝 a)) :
    Tendsto (fun r => translateLittleHolder (b r) (u r)) l (𝓝 (translateLittleHolder a v)) := by
  have hOrbit : Tendsto (fun r => translateLittleHolder (b r) v) l
      (𝓝 (translateLittleHolder a v)) :=
    (continuous_translateLittleHolder hL hα₀ hα₁ v).continuousAt.tendsto.comp hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hu (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.mp hOrbit (ε / 2) (half_pos hε)] with r hr hOrbitR
  refine (dist_triangle _ (translateLittleHolder (b r) v) _).trans_lt ?_
  rw [(translateLittleHolder (L := L) (k := k) (α := α) (b r)).isometry.dist_eq]
  exact (add_lt_add hr hOrbitR).trans_eq (add_halves ε)

/-- Translation is jointly continuous in the displacement and the little Hölder profile. -/
theorem continuous_translateLittleHolder_joint {L α : ℝ} {k : ℕ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    Continuous (fun p : ℝ × LittleHolder L k α => translateLittleHolder p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  exact tendsto_moving_translate hL hα₀ hα₁ continuous_snd.continuousAt.tendsto
    continuous_fst.continuousAt.tendsto

/-- Compact translation parameters and a compact profile family give a compact translated family. -/
theorem isCompact_translateLittleHolder_image {L α : ℝ} {k : ℕ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {S : Set ℝ} {K : Set (LittleHolder L k α)} (hS : IsCompact S) (hK : IsCompact K) :
    IsCompact ((fun p : ℝ × LittleHolder L k α => translateLittleHolder p.1 p.2) '' (S ×ˢ K)) :=
  (hS.prod hK).image (continuous_translateLittleHolder_joint hL hα₀ hα₁)

theorem continuousOn_moving_translate {L α : ℝ} {k : ℕ} {J : Set ℝ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {u : ℝ → LittleHolder L k α} {b : ℝ → ℝ}
    (hu : ContinuousOn u J) (hb : ContinuousOn b J) :
    ContinuousOn (fun s => translateLittleHolder (b s) (u s)) J := by
  intro s hs
  exact tendsto_moving_translate hL hα₀ hα₁ (hu s hs).tendsto (hb s hs).tendsto

/-- The derivative of a moving translate in the norm with one fewer spatial derivative. -/
theorem hasDerivAt_moving_translate {L α : ℝ} {k : ℕ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {u : ℝ → LittleHolder L k α} {u' : LittleHolder L k α} {v : LittleHolder L (k + 1) α}
    {b : ℝ → ℝ} {s b' : ℝ} (hu : HasDerivAt u u' s)
    (hv : lowerAxialOrder hL hα₀ hα₁ v = u s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun r => translateLittleHolder (b r) (u r))
      (translateLittleHolder (b s) u' + b' • translateLittleHolder (b s) (axialDerivative v)) s := by
  have hShift := (hasDerivAt_translateLittleHolder hL hα₀ hα₁ v (b s)).scomp s hb
  have hSecond : HasDerivAt (fun r => translateLittleHolder (b r) (u s))
      (b' • translateLittleHolder (b s) (axialDerivative v)) s := by
    change HasDerivAt (fun r => translateLittleHolder (b r) (lowerAxialOrder hL hα₀ hα₁ v))
      (b' • translateLittleHolder (b s) (axialDerivative v)) s at hShift
    rwa [hv] at hShift
  have hb' : Tendsto b (𝓝[≠] s) (𝓝 (b s)) :=
    hb.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hFirst := tendsto_moving_translate hL hα₀ hα₁ hu.tendsto_slope hb'
  apply hasDerivAt_iff_tendsto_slope.mpr
  refine (hFirst.add hSecond.tendsto_slope).congr' (Eventually.of_forall fun r => ?_)
  simp only [slope_def_module, map_smul, map_sub]
  rw [← smul_add, sub_add_sub_cancel]

theorem lowerAxialOrder_translate {L α : ℝ} {k : ℕ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (b : ℝ) (v : LittleHolder L (k + 1) α) :
    lowerAxialOrder hL hα₀ hα₁ (translateLittleHolder b v) =
      translateLittleHolder b (lowerAxialOrder hL hα₀ hα₁ v) := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  change (lowerAxialOrder hL hα₀ hα₁ (translateLittleHolder b v)) z =
    (translateLittleHolder b (lowerAxialOrder hL hα₀ hα₁ v)) z
  simp only [lowerAxialOrder_apply, translateLittleHolder_apply]

private theorem liftCircle_translate {L α : ℝ} {k : ℕ} (b z : ℝ) (v : LittleHolder L k α) :
    liftCircle L (translateLittleHolder b v) z = liftCircle L v (z + b) :=
  liftCircle_axialTranslate b v.val.val z

theorem translateLittleHolder_zero_eq {L α : ℝ} {k : ℕ} (v : LittleHolder L k α) :
    translateLittleHolder 0 v = v := by
  apply Subtype.ext
  apply Subtype.ext
  exact axialTranslate_zero_shift v.val.val

/-- Axial differentiation commutes with the translation in the same period. -/
theorem axialDerivative_translate {L α : ℝ} {k : ℕ} (b : ℝ) (v : LittleHolder L (k + 1) α) :
    axialDerivative (translateLittleHolder b v) = translateLittleHolder b (axialDerivative v) := by
  apply Subtype.ext
  apply Subtype.ext
  funext z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  change liftCircle L (axialDerivative (translateLittleHolder b v)) x =
    liftCircle L (translateLittleHolder b (axialDerivative v)) x
  rw [liftCircle_axialDerivative, liftCircle_translate, liftCircle_axialDerivative]
  rw [show liftCircle L (translateLittleHolder b v) = fun r => liftCircle L v (r + b) from
    funext fun r => liftCircle_translate b r v]
  exact deriv_comp_add_const _ _ _

/-- Translation covariance of the graph velocity gives covariance of its linearization. -/
theorem fderiv_translate_graphVelocity {L α b : ℝ} {G : X1 L α → X0 L α}
    {f : X1 L α} (y : X1 L α)
    (hf : DifferentiableAt ℝ G f)
    (hTf : DifferentiableAt ℝ G (translateLittleHolder b f))
    (hEq : (fun w => G (translateLittleHolder b w)) =ᶠ[𝓝 f]
      (fun w => translateLittleHolder b (G w))) :
    translateLittleHolder b (fderiv ℝ G f y) =
      fderiv ℝ G (translateLittleHolder b f) (translateLittleHolder b y) := by
  let T₁ := (translateLittleHolder (L := L) (α := α) (k := 3) b).toContinuousLinearEquiv.toContinuousLinearMap
  let T₀ := (translateLittleHolder (L := L) (α := α) (k := 2) b).toContinuousLinearEquiv.toContinuousLinearMap
  have hLeft : HasFDerivAt (G ∘ T₁) ((fderiv ℝ G (T₁ f)).comp T₁) f :=
    hTf.hasFDerivAt.comp f T₁.hasFDerivAt
  have hRight : HasFDerivAt (T₀ ∘ G) (T₀.comp (fderiv ℝ G f)) f :=
    T₀.hasFDerivAt.comp f hf.hasFDerivAt
  have hCompEq : (G ∘ T₁) =ᶠ[𝓝 f] (T₀ ∘ G) := hEq
  have hOp := (hRight.congr_of_eventuallyEq hCompEq).unique hLeft
  exact DFunLike.congr_fun hOp y

/-- The differentiated transport term has leading part `W ∂z(ψ^j ∂z^j h)`.
All of the remaining derivatives of `h` and `W` have order at most `j`. -/
theorem cutoff_leibniz_advection {ψ W h : ℝ → ℝ} (j : ℕ) (z : ℝ)
    (hψ : DifferentiableAt ℝ ψ z) (hW : ContDiff ℝ (j : ℕ∞ω) W)
    (hh : ContDiff ℝ ((j : ℕ∞ω) + 1) h) :
    ψ z ^ j * iteratedDeriv j (fun x => W x * deriv h x) z =
      W z * deriv (fun x => ψ x ^ j * iteratedDeriv j h x) z +
        (ψ z ^ j * (∑ i ∈ Finset.range j, (j.choose (i + 1) : ℝ) *
          iteratedDeriv (i + 1) W z * iteratedDeriv (j - (i + 1)) (deriv h) z) -
          W z * deriv (fun x => ψ x ^ j) z * iteratedDeriv j h z) := by
  have hDh : ContDiff ℝ (j : ℕ∞ω) (deriv h) := hh.deriv'
  have hDjh : DifferentiableAt ℝ (iteratedDeriv j h) z :=
    hh.differentiable_iteratedDeriv' j z
  have hPow : DifferentiableAt ℝ (fun x => ψ x ^ j) z := hψ.pow j
  have hSame : iteratedDeriv j (deriv h) z = deriv (iteratedDeriv j h) z := by
    rw [← iteratedDeriv_succ', iteratedDeriv_succ]
  rw [iteratedDeriv_fun_mul hW.contDiffAt hDh.contDiffAt, Finset.sum_range_succ',
    deriv_fun_mul hPow hDjh]
  simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero, hSame]
  ring

/-- The constant transport term cancels under the translated graph derivative in `X₀`.
The remaining advection and forcing are translated by the same shift. -/
theorem hasDerivAt_remove_constant_drift {L α s t : ℝ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {d₀ : ℝ → ℝ} {G : X1 L α → X0 L α} {f y : ℝ → X1 L α}
    {P g : ℝ → X0 L α} {dy : X0 L α}
    (hDrift : Continuous d₀)
    (hy : HasDerivAt (fun r => lowerAxialOrder hL hα₀ hα₁ (y r)) dy s)
    (hEvol : dy = fderiv ℝ G (f s) (y s) - d₀ s • axialDerivative (y s) - P s + g s)
    (hCov : translateLittleHolder (driftShift d₀ t s) (fderiv ℝ G (f s) (y s)) =
      fderiv ℝ G (translateLittleHolder (driftShift d₀ t s) (f s))
        (translateLittleHolder (driftShift d₀ t s) (y s))) :
    HasDerivAt (fun r => lowerAxialOrder hL hα₀ hα₁ (translateLittleHolder (driftShift d₀ t r) (y r)))
      (fderiv ℝ G (translateLittleHolder (driftShift d₀ t s) (f s))
        (translateLittleHolder (driftShift d₀ t s) (y s)) -
        translateLittleHolder (driftShift d₀ t s) (P s) + translateLittleHolder (driftShift d₀ t s) (g s)) s := by
  have hShift := hasDerivAt_driftShift (hDrift.intervalIntegrable s t)
    (hDrift.stronglyMeasurableAtFilter volume (𝓝 s)) hDrift.continuousAt
  rw [show (fun r => lowerAxialOrder hL hα₀ hα₁ (translateLittleHolder (driftShift d₀ t r) (y r))) =
      fun r => translateLittleHolder (driftShift d₀ t r) (lowerAxialOrder hL hα₀ hα₁ (y r)) from
    funext fun r => lowerAxialOrder_translate hL hα₀ hα₁ (driftShift d₀ t r) (y r)]
  refine (hasDerivAt_moving_translate hL hα₀ hα₁ hy rfl hShift).congr_deriv ?_
  rw [hEvol, map_add, map_sub, map_sub, map_smul, hCov]
  abel

/-- The translated lower-order product has the same advection coefficient in the moving frame. -/
theorem translated_advection_apply {L α b : ℝ}
    {F : AddCircle L → ℝ} {P : X0 L α} {y : X1 L α}
    (hP : ∀ z : AddCircle L, P z = F z * axialDerivative y z) (z : AddCircle L) :
    translateLittleHolder b P z = axialTranslate b F z * axialDerivative (translateLittleHolder b y) z := by
  rw [axialDerivative_translate]
  simp only [translateLittleHolder_apply, axialTranslate_apply, hP]

/-- An affine cutoff on the closed time window with zero left value and unit right value. -/
def timeCutoff (t d s : ℝ) : ℝ := (s - (t - d)) / d

@[simp] theorem timeCutoff_start (t d : ℝ) : timeCutoff t d (t - d) = 0 := by
  simp [timeCutoff]

@[simp] theorem timeCutoff_end (t : ℝ) {d : ℝ} (hd : 0 < d) : timeCutoff t d t = 1 := by
  rw [timeCutoff, show t - (t - d) = d by ring, div_self hd.ne']

theorem hasDerivAt_timeCutoff (t d s : ℝ) : HasDerivAt (timeCutoff t d) d⁻¹ s := by
  change HasDerivAt (fun r : ℝ => (r - (t - d)) / d) d⁻¹ s
  simpa only [one_div] using ((hasDerivAt_id' s).sub_const (t - d)).div_const d

theorem abs_timeCutoff_le_one {s t d : ℝ} (hd : 0 < d) (hs : s ∈ Icc (t - d) t) :
    |timeCutoff t d s| ≤ 1 := by
  have hPos : 0 ≤ timeCutoff t d s := div_nonneg (sub_nonneg.mpr hs.1) hd.le
  rw [abs_of_nonneg hPos, timeCutoff, div_le_iff₀ hd, one_mul]
  linarith only [hs.2]

theorem norm_timeCutoffDerivative_le {d : ℝ} (hd : 0 < d) : ‖d⁻¹‖ ≤ 2 / d := by
  rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hd.le), ← one_div]
  exact div_le_div_of_nonneg_right (by norm_num) hd.le

/-- Applying the time cutoff exports the exact zero-data equation with the operator frozen at `t`. -/
theorem hasDerivAt_timeCutoff_frozen {L α s t d : ℝ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {A : ℝ → X1 L α →L[ℝ] X0 L α} {y : ℝ → X1 L α} {P g : ℝ → X0 L α}
    (hy : HasDerivAt (fun r => lowerAxialOrder hL hα₀ hα₁ (y r)) (A s (y s) - P s + g s) s) :
    HasDerivAt (fun r => lowerAxialOrder hL hα₀ hα₁ (timeCutoff t d r • y r))
      (A t (timeCutoff t d s • y s) +
        ((A s - A t) (timeCutoff t d s • y s) - timeCutoff t d s • P s +
          timeCutoff t d s • g s + d⁻¹ • lowerAxialOrder hL hα₀ hα₁ (y s))) s := by
  have hPath : (fun r => lowerAxialOrder hL hα₀ hα₁ (timeCutoff t d r • y r)) =
      (fun r => timeCutoff t d r • lowerAxialOrder hL hα₀ hα₁ (y r)) := by
    funext r
    exact map_smul _ _ _
  rw [hPath]
  refine ((hasDerivAt_timeCutoff t d s).smul hy).congr_deriv ?_
  simp only [sub_apply, map_smul, smul_add, smul_sub]
  abel

/-- The new forcing is bounded by the original forcing and the derivative cost of the cutoff. -/
theorem norm_cutoff_forcing_le {L α s t d M : ℝ} (hd : 0 < d) (hs : s ∈ Icc (t - d) t)
    {y g : X0 L α} (hB : ‖g‖ + ‖y‖ ≤ M) :
    ‖timeCutoff t d s • g + d⁻¹ • y‖ ≤ M * (1 + 2 / d) := by
  have hg : ‖g‖ ≤ M := (le_add_of_nonneg_right (norm_nonneg y)).trans hB
  have hy : ‖y‖ ≤ M := (le_add_of_nonneg_left (norm_nonneg g)).trans hB
  refine (norm_add_le _ _).trans ?_
  simp only [norm_smul]
  calc
    _ ≤ 1 * M + (2 / d) * M := by
      apply add_le_add
      · exact mul_le_mul (by simpa only [Real.norm_eq_abs] using abs_timeCutoff_le_one hd hs)
          hg (norm_nonneg _) zero_le_one
      · exact mul_le_mul (norm_timeCutoffDerivative_le hd) hy (norm_nonneg _) (by positivity)
    _ = M * (1 + 2 / d) := by ring

/-- The translated cutoff path starts at zero and ends at the original profile at `t`. -/
theorem timeCutoff_driftShift_endpoints {L α t d : ℝ} (hd : 0 < d)
    (d₀ : ℝ → ℝ) (y : ℝ → X1 L α) :
    timeCutoff t d (t - d) • translateLittleHolder (driftShift d₀ t (t - d)) (y (t - d)) = 0 ∧
      timeCutoff t d t • translateLittleHolder (driftShift d₀ t t) (y t) = y t := by
  constructor
  · rw [timeCutoff_start, zero_smul]
  · rw [timeCutoff_end t hd, one_smul, driftShift_final, translateLittleHolder_zero_eq]

/-- Multiplication by the time cutoff preserves the pointwise transported product. -/
theorem cutoff_translated_advection_apply {L α s t d b : ℝ}
    {F : AddCircle L → ℝ} {P : X0 L α} {y : X1 L α}
    (hP : ∀ z : AddCircle L, P z = F z * axialDerivative y z) (z : AddCircle L) :
    (timeCutoff t d s • translateLittleHolder b P) z =
      axialTranslate b F z * axialDerivative (timeCutoff t d s • translateLittleHolder b y) z := by
  rw [map_smul, littleHolder_smul_apply, littleHolder_smul_apply, translated_advection_apply hP]
  ring

theorem norm_lower_cutoff_translate_le {L α s t d b M : ℝ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hd : 0 < d)
    (hs : s ∈ Icc (t - d) t) {y : X1 L α} (hy : ‖lowerAxialOrder hL hα₀ hα₁ y‖ ≤ M) :
    ‖lowerAxialOrder hL hα₀ hα₁ (timeCutoff t d s • translateLittleHolder b y)‖ ≤ M := by
  rw [map_smul, lowerAxialOrder_translate, norm_smul, (translateLittleHolder b).norm_map]
  calc
    _ ≤ 1 * ‖lowerAxialOrder hL hα₀ hα₁ y‖ :=
      mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using abs_timeCutoff_le_one hd hs)
        (norm_nonneg _)
    _ ≤ M := by simpa only [one_mul] using hy

/-- The product and interpolation estimates give the small advection bound in the actual spaces. -/
theorem norm_cutoff_advection_le {L α U M ν Cν C3 : ℝ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {Y : X1 L α} {transport : X0 L α} (hU : 0 ≤ U) (hM : 0 ≤ M)
    (hProduct : ‖transport‖ ≤ U * ‖axialDerivative Y‖ + M * C3)
    (hInterpolation : C3 ≤ ν * ‖Y‖ + Cν * ‖lowerAxialOrder hL hα₀ hα₁ Y‖) :
    ‖transport‖ ≤ (U + ν * M) * ‖Y‖ + (M * Cν) * ‖lowerAxialOrder hL hα₀ hα₁ Y‖ := by
  calc
    _ ≤ U * ‖axialDerivative Y‖ + M * C3 := hProduct
    _ ≤ U * ‖Y‖ + M * (ν * ‖Y‖ + Cν * ‖lowerAxialOrder hL hα₀ hα₁ Y‖) :=
      add_le_add (mul_le_mul_of_nonneg_left (norm_axialDerivative_apply_le Y) hU)
        (mul_le_mul_of_nonneg_left hInterpolation hM)
    _ = _ := by ring

/-- The frozen maximal-regularity estimate, with its residual supplied by the cutoff equation,
gives the uniform bound at the final time in the order-three little Hölder norm. -/
theorem norm_exterior_cutoff_endpoint_le {L α t d C C₀ Cℓ Cℓν ell ν : ℝ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hd : 0 < d)
    (Y : C(Icc (t - d) t, X1 L α)) (transport forcing residual : C(Icc (t - d) t, X0 L α))
    (shifted : Icc (t - d) t → X1 L α →L[ℝ] X0 L α) (frozen : X1 L α →L[ℝ] X0 L α)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hCℓ : 0 ≤ Cℓ) (hCℓν : 0 ≤ Cℓν)
    (hell : 0 ≤ ell) (hν : 0 ≤ ν)
    (hVariation : ∀ s, ‖shifted s - frozen‖ ≤ C * d)
    (hTransport : ∀ s, ‖transport s‖ ≤
      (C * ell + ν * Cℓ) * ‖Y s‖ + Cℓν * ‖lowerAxialOrder hL hα₀ hα₁ (Y s)‖)
    (hForce : ∀ s, ‖forcing s‖ ≤ Cℓ * (1 + 2 / d))
    (hResidual : ∀ s, residual s = (shifted s - frozen) (Y s) - transport s + forcing s)
    (hLow : ∀ s, ‖lowerAxialOrder hL hα₀ hα₁ (Y s)‖ ≤ Cℓ)
    (hMR : ‖Y‖ ≤ C₀ * ‖residual‖)
    (hSmall : C₀ * (C * ell + ν * Cℓ + C * d) ≤ 1 / 2) :
    ‖Y ⟨t, sub_le_self t hd.le, le_rfl⟩‖ ≤ 2 * C₀ * (Cℓν * Cℓ + Cℓ * (1 + 2 / d)) := by
  let ι := lowerAxialOrder (k := 2) hL hα₀ hα₁
  have hEstimate := ExteriorAbsorption.exterior_maximalReg_inequality ι Y transport forcing residual
    shifted frozen hC hC₀ hCℓ hCℓν hell hν hd hVariation hTransport hForce hResidual hMR
  have hBound := ExteriorAbsorption.exterior_time_norm_bound ι Y hC₀ hCℓ hCℓν hLow hSmall hEstimate
  exact (Y.norm_coe_le_norm ⟨t, sub_le_self t hd.le, le_rfl⟩).trans hBound

end

end DropFormation.Manuscript.AppG.ExteriorDrift
