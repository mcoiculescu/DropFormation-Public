import DropFormation.Manuscript.AppA.Lemma01EarlySpatial
import DropFormation.Manuscript.AppA.Lemma01SourceBounds
import DropFormation.Manuscript.AppA.Lemma01TruncatedVector

/-!
# Uniform component estimate for the truncated Bogovskiĭ operator

Split the actual differentiated segment integral at one half. Plancherel
gives the early-time bound and the spatial kernel gives the late-time
bound. The resulting estimate is uniform in the lower truncation.
-/

namespace DropFormation.Manuscript.AppA.Lemma01TruncationBound

open MeasureTheory Set
open DropFormation.Manuscript.AppA.Lemma01TruncatedKernel
open DropFormation.Manuscript.AppA.Lemma01EarlySpatial
open DropFormation.Manuscript.AppA.Lemma01SourceBounds
open DropFormation.Manuscript.AppA.Lemma01TruncatedVector
open scoped ContDiff SchwartzMap

noncomputable section

private theorem ofReal_truncatedDerivative (S : Set ℝ) (g ρ : Cartesian → ℝ) (x : Cartesian) :
    (truncatedDerivative S g ρ x : ℂ) =
      Lemma01FourierBridge.truncatedDerivativeKernel S (fun y ↦ (g y : ℂ)) (fun y ↦ (ρ y : ℂ)) x := by
  unfold truncatedDerivative Lemma01FourierBridge.truncatedDerivativeKernel parameterMeasure
  rw [← integral_complex_ofReal]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p ↦ by
    simp only [Lemma01FourierBridge.kernelIntegrand, Lemma01LateKernel.derivativeKernel,
      Complex.ofReal_mul, mul_assoc]

/-- One physical derivative of each scalar component of the Bogovskiĭ
truncation obeys a uniform $L^2$ bound. The two constants depend only on
the bump and, for the late piece, the derivative direction. -/
theorem exists_truncatedComponent_derivative_L2
    {φ : Cartesian → ℝ} (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ)
    (j : Fin 3) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧
      ∀ {g : Cartesian → ℝ}, Measurable g → Integrable g → MemLp g 2 volume →
        ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
          MemLp (fun x ↦ fderiv ℝ (truncatedComponent (Ioc ε 1) g φ) x
            (EuclideanSpace.single j 1)) 2 volume ∧
          (∫ x : Cartesian, (fderiv ℝ (truncatedComponent (Ioc ε 1) g φ) x
            (EuclideanSpace.single j 1)) ^ 2) ≤
              A * (∫ y : Cartesian, g y ^ 2) + B * (∫ y : Cartesian, |g y|) ^ 2 := by
  let e : Cartesian := EuclideanSpace.single j 1
  let ρ := fun z : Cartesian ↦ fderiv ℝ φ z e
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hρcont : Continuous ρ := (hφ₁.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hρK : HasCompactSupport ρ := hφK.fderiv_apply ℝ e
  have hρ₂ : MemLp ρ 2 volume := hρcont.memLp_of_hasCompactSupport hρK
  let φC : Cartesian → ℂ := Complex.ofRealCLM ∘ φ
  have hφCK : HasCompactSupport φC := hφK.comp_left (map_zero Complex.ofRealCLM)
  have hφC : ContDiff ℝ ∞ φC := Complex.ofRealCLM.contDiff.comp hφ
  let φS := hφCK.toSchwartzMap hφC
  have hCastDeriv (z : Cartesian) : fderiv ℝ φS z e = (ρ z : ℂ) := by
    have h := Complex.ofRealCLM.hasFDerivAt.comp z
      (hφ₁.differentiable one_ne_zero z).hasFDerivAt
    exact congrArg (fun L : Cartesian →L[ℝ] ℂ ↦ L e) h.fderiv
  obtain ⟨C, hC, hEarly⟩ := exists_earlySpatialDerivative_L2 φS
  have hB : 0 ≤ ∫ z : Cartesian, ρ z ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  refine ⟨2 * C, 16 * ∫ z : Cartesian, ρ z ^ 2, mul_nonneg (by norm_num) hC,
    mul_nonneg (by norm_num) hB, ?_⟩
  intro g hg hg₁ hg₂ ε hε hεhalf
  let gC := fun x : Cartesian ↦ (g x : ℂ)
  let D₁ := truncatedDerivative (Ioc ε (1 / 2 : ℝ)) g ρ
  let D₂ := Lemma01LateKernel.lateDerivative g ρ
  have hCast (x : Cartesian) : (D₁ x : ℂ) = earlySpatialDerivative gC φS j ε x := by
    unfold earlySpatialDerivative
    simp_rw [show EuclideanSpace.single j (1 : ℝ) = e from rfl, hCastDeriv]
    exact ofReal_truncatedDerivative _ _ _ _
  obtain ⟨hEarlyMem, hEarlyBound⟩ :=
    hEarly (g := gC) (Complex.continuous_ofReal.measurable.comp hg) hg₁.ofReal hg₂.ofReal j hε
  have hD₁ : MemLp D₁ 2 volume := by
    have h := hEarlyMem.continuousLinearMap_comp Complex.reCLM
    convert h using 1
    funext x
    rw [← hCast]
    rfl
  have hD₁Bound : (∫ x : Cartesian, D₁ x ^ 2) ≤ C * (∫ y : Cartesian, g y ^ 2) := by
    simpa only [← hCast, Complex.norm_real, Real.norm_eq_abs, sq_abs, gC] using hEarlyBound
  obtain ⟨hD₂, hD₂Bound⟩ := Lemma01LateKernel.lateDerivative_L2 hg hg₁ hρcont.measurable hρ₂
  obtain ⟨Cρ, hCρ⟩ := hρcont.norm.bddAbove_range_of_hasCompactSupport hρK.norm
  have hTime (x : Cartesian) : truncatedDerivative (Ioc ε 1) g ρ x = D₁ x + D₂ x := by
    rw [truncatedDerivative_split hε hεhalf (by norm_num : (1 / 2 : ℝ) ≤ 1)
      hg hg₁ hρcont.measurable (fun z ↦ hCρ (mem_range_self z)) x,
      truncatedDerivative_eq_lateDerivative]
  have hDiff (x : Cartesian) : fderiv ℝ (truncatedComponent (Ioc ε 1) g φ) x e = D₁ x + D₂ x := by
    have hFin : volume (Ioc ε (1 : ℝ)) < ⊤ :=
      (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
    exact ((contDiff_and_fderiv_truncatedComponent measurableSet_Ioc hFin hε
      (fun _ ht ↦ ht.1.le) hg hg₁ hφ₁ hφK).2 x e).trans (hTime x)
  simp_rw [show EuclideanSpace.single j (1 : ℝ) = e from rfl, hDiff]
  have hSum : MemLp (fun x ↦ D₁ x + D₂ x) 2 volume := hD₁.add hD₂
  refine ⟨hSum, ?_⟩
  have hI₁ := (memLp_two_iff_integrable_sq hD₁.aestronglyMeasurable).1 hD₁
  have hI₂ := (memLp_two_iff_integrable_sq hD₂.aestronglyMeasurable).1 hD₂
  have hISum := (memLp_two_iff_integrable_sq hSum.aestronglyMeasurable).1 hSum
  calc
    _ ≤ ∫ x : Cartesian, 2 * (D₁ x ^ 2 + D₂ x ^ 2) :=
      integral_mono hISum ((hI₁.add hI₂).const_mul 2) fun x ↦ by
        nlinarith [sq_nonneg (D₁ x - D₂ x)]
    _ = 2 * ((∫ x : Cartesian, D₁ x ^ 2) + ∫ x : Cartesian, D₂ x ^ 2) := by
      rw [integral_const_mul, integral_add hI₁ hI₂]
    _ ≤ 2 * (C * (∫ y : Cartesian, g y ^ 2) +
        8 * (∫ y : Cartesian, |g y|) ^ 2 * (∫ z : Cartesian, ρ z ^ 2)) :=
      mul_le_mul_of_nonneg_left (add_le_add hD₁Bound hD₂Bound) (by norm_num)
    _ = _ := by dsimp only [ρ, e]; ring

set_option maxHeartbeats 600000 in
/-- A single Cartesian entry of the gradient of the truncated vector field
has the squared scale bound $C D^5$ in the normalized star domain. -/
theorem exists_truncatedBogovskii_gradient_entry_L2
    {bump : Cartesian → ℝ} (hω : ContDiff ℝ ∞ bump) (hωK : HasCompactSupport bump)
    (i j : Fin 3) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {q : Cartesian → ℝ}, ContDiff ℝ 1 q → HasCompactSupport q →
        ∀ {U : Set Cartesian}, MeasurableSet U → Function.support q ⊆ U →
          ∀ {D : ℝ}, 1 ≤ D → U ⊆ Metric.closedBall 0 D →
            ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
              MemLp (fun x ↦ fderiv ℝ (truncatedBogovskii (Ioc ε 1) q bump) x
                (EuclideanSpace.single j 1) i) 2 volume ∧
              (∫ x : Cartesian, (fderiv ℝ (truncatedBogovskii (Ioc ε 1) q bump) x
                (EuclideanSpace.single j 1) i) ^ 2) ≤ C * D ^ 5 * ∫ y, q y ^ 2 := by
  let e : Cartesian := EuclideanSpace.single j 1
  let φ := coordinateProduct bump i
  let V := Real.pi * 4 / 3
  have hV : 0 ≤ V := by dsimp only [V]; positivity
  have hω₁ : ContDiff ℝ 1 bump := hω.of_le (by simp)
  have hφ : ContDiff ℝ ∞ φ := (EuclideanSpace.proj i).contDiff.mul hω
  have hφK : HasCompactSupport φ := hωK.mul_left
  obtain ⟨A₁, B₁, hA₁, hB₁, hb₁⟩ := exists_truncatedComponent_derivative_L2 hφ hφK j
  obtain ⟨A₂, B₂, hA₂, hB₂, hb₂⟩ := exists_truncatedComponent_derivative_L2 hω hωK j
  refine ⟨2 * ((A₁ + B₁ * V) + (A₂ + B₂ * V)),
    mul_nonneg (by norm_num) (add_nonneg (add_nonneg hA₁ (mul_nonneg hB₁ hV))
      (add_nonneg hA₂ (mul_nonneg hB₂ hV))), ?_⟩
  intro q hq hqK U hU hqSupp D hD hBall ε hε hεhalf
  let r := coordinateProduct q i
  let I := ∫ y : Cartesian, q y ^ 2
  have hI : 0 ≤ I := integral_nonneg fun _ ↦ sq_nonneg _
  have hq₁ : Integrable q := hq.continuous.integrable_of_hasCompactSupport hqK
  have hq₂ : MemLp q 2 volume := hq.continuous.memLp_of_hasCompactSupport hqK
  have hr : Measurable r := (EuclideanSpace.proj i).continuous.measurable.mul hq.continuous.measurable
  obtain ⟨hr₁, hr₂, _, hrSq⟩ := coordinate_source_bounds hq₁ hq₂ (hqSupp.trans hBall) i
  have hD₀ : 0 ≤ D := zero_le_one.trans hD
  have hFin : (volume : Measure Cartesian) U < ⊤ :=
    (measure_mono hBall).trans_lt (isCompact_closedBall (0 : Cartesian) D).measure_lt_top
  have hPower₀ : 1 ≤ D ^ 5 := one_le_pow₀ hD
  have hPower₂ : D ^ 2 ≤ D ^ 5 := pow_le_pow_right₀ hD (by norm_num)
  have hPower₃ : D ^ 3 ≤ D ^ 5 := pow_le_pow_right₀ hD (by norm_num)
  have hqAbsSq : (∫ y : Cartesian, |q y|) ^ 2 ≤ V * D ^ 5 * I := by
    calc
      _ ≤ (volume : Measure Cartesian).real U * I :=
        (integrable_and_integral_abs_sq_le hU hFin hq₂ hqSupp).2
      _ ≤ V * D ^ 3 * I := mul_le_mul_of_nonneg_right (volume_real_le_radius_cube hD₀ hBall) hI
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPower₃ hV) hI
  have hrAbsSq : (∫ y : Cartesian, |r y|) ^ 2 ≤ V * D ^ 5 * I :=
    integral_coordinate_abs_sq_le_radius_pow hq₁ hq₂ hD₀ hU hqSupp hBall i
  let f₁ := truncatedComponent (Ioc ε 1) q φ
  let f₂ := truncatedComponent (Ioc ε 1) r bump
  let d₁ := fun x : Cartesian ↦ fderiv ℝ f₁ x e
  let d₂ := fun x : Cartesian ↦ fderiv ℝ f₂ x e
  obtain ⟨hd₁, hEst₁⟩ := hb₁ hq.continuous.measurable hq₁ hq₂ hε hεhalf
  obtain ⟨hd₂, hEst₂⟩ := hb₂ hr hr₁ hr₂ hε hεhalf
  have hEst₁' : (∫ x, d₁ x ^ 2) ≤ (A₁ + B₁ * V) * D ^ 5 * I := by
    calc
      _ ≤ A₁ * I + B₁ * (∫ y : Cartesian, |q y|) ^ 2 := hEst₁
      _ ≤ A₁ * (D ^ 5 * I) + B₁ * (V * D ^ 5 * I) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hI hPower₀) hA₁)
          (mul_le_mul_of_nonneg_left hqAbsSq hB₁)
      _ = _ := by ring
  have hEst₂' : (∫ x, d₂ x ^ 2) ≤ (A₂ + B₂ * V) * D ^ 5 * I := by
    calc
      _ ≤ A₂ * (∫ y : Cartesian, r y ^ 2) + B₂ * (∫ y : Cartesian, |r y|) ^ 2 := hEst₂
      _ ≤ A₂ * (D ^ 5 * I) + B₂ * (V * D ^ 5 * I) :=
        add_le_add
          (mul_le_mul_of_nonneg_left (hrSq.trans (mul_le_mul_of_nonneg_right hPower₂ hI)) hA₂)
          (mul_le_mul_of_nonneg_left hrAbsSq hB₂)
      _ = _ := by ring
  have hSfin : volume (Ioc ε (1 : ℝ)) < ⊤ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have hLower : ∀ t ∈ Ioc ε (1 : ℝ), ε ≤ t := fun _ ht ↦ ht.1.le
  have hc := contDiff_truncatedBogovskii measurableSet_Ioc hSfin hε hLower hq hω₁ hqK hωK
  have hc₁ : ContDiff ℝ 1 f₁ := (contDiff_and_fderiv_truncatedComponent measurableSet_Ioc hSfin
    hε hLower hq.continuous.measurable hq₁ (hφ.of_le (by simp)) hφK).1
  have hc₂ : ContDiff ℝ 1 f₂ := (contDiff_and_fderiv_truncatedComponent measurableSet_Ioc hSfin
    hε hLower hr hr₁ hω₁ hωK).1
  have hEntry (x : Cartesian) : fderiv ℝ (truncatedBogovskii (Ioc ε 1) q bump) x e i =
      d₁ x - d₂ x := by
    have hProj := (EuclideanSpace.proj i).hasFDerivAt.comp x
      (hc.differentiable one_ne_zero x).hasFDerivAt
    have hSub := ((hc₁.differentiable one_ne_zero x).hasFDerivAt).sub
      (hc₂.differentiable one_ne_zero x).hasFDerivAt
    exact congrArg (fun L : Cartesian →L[ℝ] ℝ ↦ L e) (hProj.unique hSub)
  simp_rw [show EuclideanSpace.single j (1 : ℝ) = e from rfl, hEntry]
  have hDiff : MemLp (fun x ↦ d₁ x - d₂ x) 2 volume := hd₁.sub hd₂
  refine ⟨hDiff, ?_⟩
  have hI₁ := (memLp_two_iff_integrable_sq hd₁.aestronglyMeasurable).1 hd₁
  have hI₂ := (memLp_two_iff_integrable_sq hd₂.aestronglyMeasurable).1 hd₂
  have hIDiff := (memLp_two_iff_integrable_sq hDiff.aestronglyMeasurable).1 hDiff
  calc
    _ ≤ ∫ x, 2 * (d₁ x ^ 2 + d₂ x ^ 2) :=
      integral_mono hIDiff ((hI₁.add hI₂).const_mul 2) fun x ↦ by
        nlinarith [sq_nonneg (d₁ x + d₂ x)]
    _ = 2 * ((∫ x, d₁ x ^ 2) + ∫ x, d₂ x ^ 2) := by
      rw [integral_const_mul, integral_add hI₁ hI₂]
    _ ≤ 2 * ((A₁ + B₁ * V) * D ^ 5 * I + (A₂ + B₂ * V) * D ^ 5 * I) :=
      mul_le_mul_of_nonneg_left (add_le_add hEst₁' hEst₂') (by norm_num)
    _ = _ := by dsimp only [I]; ring

/-- The Cartesian gradient with its Euclidean matrix norm. -/
def gradientEntries (u : Cartesian → Cartesian) (x : Cartesian) :
    EuclideanSpace ℝ (Fin 3 × Fin 3) :=
  WithLp.toLp 2 fun ij : Fin 3 × Fin 3 ↦ fderiv ℝ u x (EuclideanSpace.single ij.2 1) ij.1

theorem norm_gradientEntries_sq (u : Cartesian → Cartesian) (x : Cartesian) :
    ‖gradientEntries u x‖ ^ 2 =
      ∑ ij : Fin 3 × Fin 3, (fderiv ℝ u x (EuclideanSpace.single ij.2 1) ij.1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

set_option maxHeartbeats 600000 in
/-- The actual matrix gradient of the normalized truncated Bogovskiĭ
field has the squared scale bound $C D^5$, uniformly in the truncation. -/
theorem exists_truncatedBogovskii_gradient_L2
    {bump : Cartesian → ℝ} (hω : ContDiff ℝ ∞ bump) (hωK : HasCompactSupport bump) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {q : Cartesian → ℝ}, ContDiff ℝ 1 q → HasCompactSupport q →
        ∀ {U : Set Cartesian}, MeasurableSet U → Function.support q ⊆ U →
          ∀ {D : ℝ}, 1 ≤ D → U ⊆ Metric.closedBall 0 D →
            ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 / 2 →
              MemLp (gradientEntries (truncatedBogovskii (Ioc ε 1) q bump)) 2 volume ∧
              (∫ x : Cartesian, ‖gradientEntries (truncatedBogovskii (Ioc ε 1) q bump) x‖ ^ 2) ≤
                C * D ^ 5 * ∫ y, q y ^ 2 := by
  classical
  choose C hC hBound using fun ij : Fin 3 × Fin 3 ↦
    exists_truncatedBogovskii_gradient_entry_L2 hω hωK ij.1 ij.2
  refine ⟨∑ ij, C ij, Finset.sum_nonneg (fun ij _ ↦ hC ij), ?_⟩
  intro q hq hqK U hU hSupp D hD hBall ε hε hεhalf
  let u := truncatedBogovskii (Ioc ε 1) q bump
  let entry := fun (ij : Fin 3 × Fin 3) (x : Cartesian) ↦
    fderiv ℝ u x (EuclideanSpace.single ij.2 1) ij.1
  have hEntry (ij : Fin 3 × Fin 3) := hBound ij hq hqK hU hSupp hD hBall hε hεhalf
  have hEntryI (ij : Fin 3 × Fin 3) : Integrable (fun x ↦ entry ij x ^ 2) :=
    (memLp_two_iff_integrable_sq (hEntry ij).1.aestronglyMeasurable).1 (hEntry ij).1
  have hSfin : volume (Ioc ε (1 : ℝ)) < ⊤ :=
    (measure_mono Ioc_subset_Icc_self).trans_lt isCompact_Icc.measure_lt_top
  have hu : ContDiff ℝ 1 u := contDiff_truncatedBogovskii measurableSet_Ioc hSfin hε
    (fun _ ht ↦ ht.1.le) hq (hω.of_le (by simp)) hqK hωK
  have hGrad : Continuous (gradientEntries u) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 × Fin 3 ↦ ℝ)).comp
    apply continuous_pi
    intro ij
    exact (PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) ij.1).comp
      ((hu.continuous_fderiv one_ne_zero).clm_apply continuous_const)
  have hNorm : Integrable (fun x ↦ ‖gradientEntries u x‖ ^ 2) := by
    simpa only [norm_gradientEntries_sq] using
      integrable_finsetSum (ι := Fin 3 × Fin 3) Finset.univ (fun ij _ ↦ hEntryI ij)
  refine ⟨(memLp_two_iff_integrable_sq_norm hGrad.aestronglyMeasurable).2 hNorm, ?_⟩
  calc
    _ = ∑ ij : Fin 3 × Fin 3, ∫ x : Cartesian, entry ij x ^ 2 := by
      simp_rw [norm_gradientEntries_sq]
      exact integral_finsetSum Finset.univ (fun ij _ ↦ hEntryI ij)
    _ ≤ ∑ ij : Fin 3 × Fin 3, C ij * D ^ 5 * ∫ y : Cartesian, q y ^ 2 :=
      Finset.sum_le_sum fun ij _ ↦ (hEntry ij).2
    _ = _ := by rw [Finset.sum_mul, Finset.sum_mul]

end

end DropFormation.Manuscript.AppA.Lemma01TruncationBound
