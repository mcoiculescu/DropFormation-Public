import DropFormation.Definitions.PeriodicSobolev
import DropFormation.Manuscript.S08.ParameterDilation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Period dilation of the Sobolev data in §8

The period contraction preserves normalized Haar measure and the index of
each Fourier mode. Changing the period therefore changes only the Fourier
weights and the constant amplitude scaling in the Sobolev norm.
-/

namespace DropFormation.Manuscript.S08.SobolevDilation

open AddCircle Filter MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

/-- The period contraction, with the two periods named independently so
the reverse map has the same type as the original data. -/
def circleContract (L M : ℝ) [Fact (0 < L)] [Fact (0 < M)] : AddCircle M ≃ₜ AddCircle L :=
  AddCircle.homeomorphAddCircle M L (Fact.out : 0 < M).ne' (Fact.out : 0 < L).ne'

theorem circleContract_coe {a L M : ℝ} [Fact (0 < L)] [Fact (0 < M)]
    (ha : 0 < a) (hM : a * L = M) (x : ℝ) :
    circleContract L M (x : AddCircle M) = (a⁻¹ * x : ℝ) := by
  rw [circleContract, AddCircle.homeomorphAddCircle_apply_mk]
  congr 1
  rw [← hM]
  field_simp [ha.ne', (Fact.out : 0 < L).ne']

theorem circleContract_measurePreserving (L M : ℝ) [Fact (0 < L)] [Fact (0 < M)] :
    MeasurePreserving (circleContract L M) (@haarAddCircle M _) (@haarAddCircle L _) := by
  let e := AddCircle.equivAddCircle M L (Fact.out : 0 < M).ne' (Fact.out : 0 < L).ne'
  let μ := Measure.map (circleContract L M) (@haarAddCircle M _)
  have hc : Continuous (circleContract L M) := (circleContract L M).continuous
  have _ : IsAddHaarMeasure μ :=
    e.isAddHaarMeasure_map (@haarAddCircle M _) hc (circleContract L M).symm.continuous
  have _ : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map hc.measurable.aemeasurable
  refine ⟨hc.measurable, ?_⟩
  change μ = addHaarMeasure ⊤
  exact ((addHaarMeasure_eq_iff ⊤ μ).mpr
    (by simpa only [PositiveCompacts.coe_top] using (measure_univ (μ := μ)))).symm

theorem fourier_circleContract {a L M : ℝ} [Fact (0 < L)] [Fact (0 < M)]
    (ha : 0 < a) (hM : a * L = M) (n : ℤ) (x : AddCircle M) :
    fourier (T := M) n x = fourier n (circleContract L M x) := by
  obtain ⟨y, rfl⟩ := Quotient.exists_rep x
  rw [circleContract_coe ha hM]
  simp only [fourier_coe_apply]
  congr 1
  rw [← hM]
  push_cast
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hLC : (L : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : 0 < L).ne'
  field_simp [haC, hLC]

/-- Pull back a real (L^2) class along the measure-preserving period
contraction and multiply its amplitude by (a). -/
def dilateL2 (a L M : ℝ) [Fact (0 < L)] [Fact (0 < M)] (f : CircleL2 L) : CircleL2 M :=
  a • Lp.compMeasurePreserving (circleContract L M) (circleContract_measurePreserving L M) f

theorem dilateL2_ae (a L M : ℝ) [Fact (0 < L)] [Fact (0 < M)] (f : CircleL2 L) :
    dilateL2 a L M f =ᵐ[@haarAddCircle M _] fun x => a * f (circleContract L M x) := by
  let g := Lp.compMeasurePreserving (circleContract L M) (circleContract_measurePreserving L M) f
  filter_upwards [Lp.coeFn_smul a g, Lp.coeFn_compMeasurePreserving f (circleContract_measurePreserving L M)]
    with x hx hg
  change dilateL2 a L M f x = a * g x at hx
  exact hx.trans (congrArg (a * ·) hg)

theorem circleFourierCoeff_dilateL2 {a L M : ℝ} [Fact (0 < L)] [Fact (0 < M)]
    (ha : 0 < a) (hM : a * L = M) (f : CircleL2 L) (n : ℤ) :
    circleFourierCoeff M (dilateL2 a L M f) n = a • circleFourierCoeff L f n := by
  let e := circleContract L M
  have hMP := circleContract_measurePreserving L M
  let F := fun x : AddCircle L => fourier (-n) x * circleComplexify L f x
  have hcL : circleComplexify L f =ᵐ[@haarAddCircle L _] fun x => (f x : ℂ) :=
    Complex.ofRealCLM.coeFn_compLp f
  have hc : ∀ᵐ x ∂(@haarAddCircle M _), circleComplexify L f (e x) = (f (e x) : ℂ) :=
    hcL.comp_tendsto hMP.quasiMeasurePreserving.tendsto_ae
  have hEq : (fun x : AddCircle M => fourier (-n) x * circleComplexify M (dilateL2 a L M f) x)
      =ᵐ[@haarAddCircle M _] fun x => (a : ℂ) * F (e x) := by
    filter_upwards [Complex.ofRealCLM.coeFn_compLp (dilateL2 a L M f), dilateL2_ae a L M f, hc]
      with x hx hd hcx
    change circleComplexify M (dilateL2 a L M f) x = (dilateL2 a L M f x : ℂ) at hx
    rw [hx, hd, fourier_circleContract ha hM, Complex.ofReal_mul]
    change fourier (-n) (e x) * ((a : ℂ) * (f (e x) : ℂ)) =
      (a : ℂ) * (fourier (-n) (e x) * circleComplexify L f (e x))
    rw [hcx]
    ring
  change (∫ x : AddCircle M, fourier (-n) x * circleComplexify M (dilateL2 a L M f) x
    ∂haarAddCircle) = (a : ℂ) * (∫ x : AddCircle L, F x ∂haarAddCircle)
  rw [integral_congr_ae hEq, integral_const_mul, hMP.integral_comp e.isClosedEmbedding.measurableEmbedding F]

theorem dilatedWeight_factor_pos (a s : ℝ) :
    0 < (max 1 (a⁻¹ ^ (2 : ℕ))) ^ (s / 2) :=
  Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _

theorem dilatedWeight_le {a L M s : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hM : a * L = M) (hs : 0 ≤ s) (n : ℤ) :
    circleSobolevWeight M s n ≤
      (max 1 (a⁻¹ ^ (2 : ℕ))) ^ (s / 2) * circleSobolevWeight L s n := by
  have hFrequency : circleFrequency M n = a⁻¹ * circleFrequency L n := by
    rw [← hM]
    unfold circleFrequency
    field_simp [ha.ne', hL.ne']
  let C : ℝ := max 1 (a⁻¹ ^ (2 : ℕ))
  let ω := circleFrequency L n
  have hC : 0 ≤ C := zero_le_one.trans (le_max_left _ _)
  have hBase : 1 + (a⁻¹ * ω) ^ (2 : ℕ) ≤ C * (1 + ω ^ (2 : ℕ)) := by
    rw [mul_pow, mul_add, mul_one]
    exact add_le_add (le_max_left _ _)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg ω))
  unfold circleSobolevWeight
  rw [hFrequency]
  change (1 + (a⁻¹ * ω) ^ (2 : ℕ)) ^ (s / 2) ≤ C ^ (s / 2) * (1 + ω ^ (2 : ℕ)) ^ (s / 2)
  rw [← Real.mul_rpow hC (by positivity)]
  exact Real.rpow_le_rpow (by positivity) hBase (div_nonneg hs (by norm_num))

def dilationBound (a s : ℝ) : ℝ := (max 1 (a⁻¹ ^ (2 : ℕ))) ^ (s / 2)

theorem dilationBound_pos (a s : ℝ) : 0 < dilationBound a s := dilatedWeight_factor_pos a s

private theorem scaledWeight_norm_le {a L M s : ℝ} (ha : 0 < a) (hL : 0 < L)
    (hM : a * L = M) (hs : 0 ≤ s) (n : ℤ) (x : ℂ) :
    ‖circleSobolevWeight M s n • (a • x)‖ ≤
      ‖(a * dilationBound a s) • (circleSobolevWeight L s n • x)‖ := by
  have hD := dilationBound_pos a s
  simp only [norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg (mul_nonneg ha.le hD.le),
    Real.norm_of_nonneg (circleSobolevWeight_pos M s n).le,
    Real.norm_of_nonneg (circleSobolevWeight_pos L s n).le]
  calc
    _ ≤ (dilationBound a s * circleSobolevWeight L s n) * (a * ‖x‖) :=
      mul_le_mul_of_nonneg_right (dilatedWeight_le ha hL hM hs n) (mul_nonneg ha.le (norm_nonneg _))
    _ = _ := by ring

/-- Dilation on the actual weighted Fourier data, with the underlying real
    (L^2) class transported by the normalized-Haar reperiodization. -/
def dilateData {a L M s : ℝ} [Fact (0 < L)] [Fact (0 < M)]
    (ha : 0 < a) (hM : a * L = M) (hs : 0 ≤ s) (f : PeriodicSobolev L s) :
    PeriodicSobolev M s where
  toL2 := dilateL2 a L M f.toL2
  mem_weighted := by
    let g := (a * dilationBound a s) • f.weightedFourier
    apply memℓp_gen
    refine ((lp.memℓp g).summable (by norm_num)).of_nonneg_of_le (fun _ => by positivity) ?_
    intro n
    apply Real.rpow_le_rpow (norm_nonneg _) ?_ (by positivity)
    change ‖circleSobolevWeight M s n • circleFourierCoeff M (dilateL2 a L M f.toL2) n‖ ≤
      ‖(a * dilationBound a s) • (circleSobolevWeight L s n • circleFourierCoeff L f.toL2 n)‖
    rw [circleFourierCoeff_dilateL2 ha hM]
    exact scaledWeight_norm_le ha (Fact.out : 0 < L) hM hs n _

theorem dilateData_fourier {a L M s : ℝ} [Fact (0 < L)] [Fact (0 < M)]
    (ha : 0 < a) (hM : a * L = M) (hs : 0 ≤ s) (f : PeriodicSobolev L s) (n : ℤ) :
    circleFourierCoeff M (dilateData ha hM hs f).toL2 n = a • circleFourierCoeff L f.toL2 n :=
  circleFourierCoeff_dilateL2 ha hM f.toL2 n

theorem dist_dilateData_le {a L M s : ℝ} [Fact (0 < L)] [Fact (0 < M)]
    (ha : 0 < a) (hM : a * L = M) (hs : 0 ≤ s) (f g : PeriodicSobolev L s) :
    dist (dilateData ha hM hs f) (dilateData ha hM hs g) ≤ (a * dilationBound a s) * dist f g := by
  rw [PeriodicSobolev.dist_eq_weightedFourier, PeriodicSobolev.dist_eq_weightedFourier,
    ← Real.norm_of_nonneg (mul_nonneg ha.le (dilationBound_pos a s).le), ← norm_smul]
  apply lp.norm_mono (by norm_num)
  intro n
  change ‖circleSobolevWeight M s n • circleFourierCoeff M (dilateData ha hM hs f).toL2 n -
      circleSobolevWeight M s n • circleFourierCoeff M (dilateData ha hM hs g).toL2 n‖ ≤
    ‖(a * dilationBound a s) • (circleSobolevWeight L s n • circleFourierCoeff L f.toL2 n -
      circleSobolevWeight L s n • circleFourierCoeff L g.toL2 n)‖
  rw [dilateData_fourier ha hM hs f n, dilateData_fourier ha hM hs g n, ← smul_sub, ← smul_sub, ← smul_sub]
  exact scaledWeight_norm_le ha (Fact.out : 0 < L) hM hs n _

theorem continuous_dilateData {a L M s : ℝ} [Fact (0 < L)] [Fact (0 < M)]
    (ha : 0 < a) (hM : a * L = M) (hs : 0 ≤ s) :
    Continuous (dilateData ha hM hs) := by
  have h : LipschitzWith (Real.toNNReal (a * dilationBound a s)) (dilateData ha hM hs) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    rw [Real.coe_toNNReal _ (mul_nonneg ha.le (dilationBound_pos a s).le)]
    exact dist_dilateData_le ha hM hs f g
  exact h.continuous

/-- Rescaling the period and the radius is a homeomorphism of the data
spaces at the same Sobolev order. -/
def sobolevDilation {a L M s : ℝ} [Fact (0 < L)] [Fact (0 < M)]
    (ha : 0 < a) (hM : a * L = M) (hs : 0 ≤ s) :
    PeriodicSobolev L s ≃ₜ PeriodicSobolev M s := by
  have ha' : 0 < a⁻¹ := inv_pos.mpr ha
  have hL : a⁻¹ * M = L := by rw [← hM, ← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul]
  refine ⟨⟨dilateData ha hM hs, dilateData ha' hL hs, ?_, ?_⟩,
    continuous_dilateData ha hM hs, continuous_dilateData ha' hL hs⟩
  · intro f
    apply PeriodicSobolev.weightedFourier_injective
    apply lp.ext
    funext n
    change circleSobolevWeight L s n •
      circleFourierCoeff L (dilateData ha' hL hs (dilateData ha hM hs f)).toL2 n =
        circleSobolevWeight L s n • circleFourierCoeff L f.toL2 n
    rw [dilateData_fourier ha' hL hs, dilateData_fourier ha hM hs, inv_smul_smul₀ ha.ne']
  · intro g
    apply PeriodicSobolev.weightedFourier_injective
    apply lp.ext
    funext n
    change circleSobolevWeight M s n •
      circleFourierCoeff M (dilateData ha hM hs (dilateData ha' hL hs g)).toL2 n =
        circleSobolevWeight M s n • circleFourierCoeff M g.toL2 n
    rw [dilateData_fourier ha hM hs, dilateData_fourier ha' hL hs, smul_inv_smul₀ ha.ne']

theorem continuousProfile_sobolevDilation {a L M s : ℝ} [Fact (0 < L)] [Fact (0 < M)]
    (ha : 0 < a) (hM : a * L = M) (hs : 1 ≤ s) (f : PeriodicSobolev L s) (x : AddCircle M) :
    (sobolevDilation ha hM (zero_le_one.trans hs) f).continuousProfile x =
      a * f.continuousProfile (circleContract L M x) := by
  let E := sobolevDilation ha hM (zero_le_one.trans hs)
  let g : C(AddCircle M, ℝ) :=
    ⟨fun y => a * f.continuousProfile (circleContract L M y),
      continuous_const.mul (f.continuousProfile.continuous.comp (circleContract L M).continuous)⟩
  have hg : (E f).continuousProfile = g := by
    apply (ContinuousMap.toLp_inj (p := 2) (μ := @haarAddCircle M _) (𝕜 := ℝ)).mp
    rw [PeriodicSobolev.continuousProfile_toL2 _ hs]
    change dilateL2 a L M f.toL2 = ContinuousMap.toLp 2 (@haarAddCircle M _) ℝ g
    have hf : f.toL2 =ᵐ[@haarAddCircle L _] f.continuousProfile := by
      rw [← PeriodicSobolev.continuousProfile_toL2 f hs]
      exact ContinuousMap.coeFn_toLp _ _
    have hf' : ∀ᵐ y ∂(@haarAddCircle M _),
        f.toL2 (circleContract L M y) = f.continuousProfile (circleContract L M y) :=
      hf.comp_tendsto (circleContract_measurePreserving L M).quasiMeasurePreserving.tendsto_ae
    have hg' : ContinuousMap.toLp 2 (@haarAddCircle M _) ℝ g =ᵐ[@haarAddCircle M _] g :=
      ContinuousMap.coeFn_toLp _ _
    apply Lp.ext
    filter_upwards [dilateL2_ae a L M f.toL2, hg', hf'] with y hy hgy hfy
    rw [hy, hgy, hfy]
    rfl
  exact congrFun (congrArg DFunLike.coe hg) x

theorem sobolevDilation_liftCircle {a L s : ℝ} [Fact (0 < L)] [Fact (0 < a * L)]
    (ha : 0 < a) (hs : 1 ≤ s) (f : PeriodicSobolev L s) (x : ℝ) :
    liftCircle (a * L) (sobolevDilation ha rfl (zero_le_one.trans hs) f).continuousProfile x =
      a * liftCircle L f.continuousProfile (a⁻¹ * x) := by
  unfold liftCircle
  rw [continuousProfile_sobolevDilation ha rfl hs, circleContract_coe ha rfl]

theorem sobolevDilation_profile_eq_scaledRadius {a L s : ℝ} [Fact (0 < L)] [Fact (0 < a * L)]
    (ha : 0 < a) (hs : 1 ≤ s) (f : PeriodicSobolev L s) :
    ((sobolevDilation ha rfl (zero_le_one.trans hs) f).continuousProfile : AddCircle (a * L) → ℝ) =
      ParameterDilation.scaledRadius ha (Fact.out : 0 < L) f.continuousProfile := by
  funext x
  exact continuousProfile_sobolevDilation ha rfl hs f x

theorem sobolevDilation_preserves_positive_open {a L M s : ℝ} [Fact (0 < L)] [Fact (0 < M)]
    (ha : 0 < a) (hM : a * L = M) (hs : 1 ≤ s) {U : Set (PeriodicSobolev L s)}
    (hU : IsOpen U) (hNonempty : U.Nonempty) (hPositive : ∀ f ∈ U, ∀ x, 0 < f.continuousProfile x) :
    let E := sobolevDilation ha hM (zero_le_one.trans hs)
    IsOpen (E '' U) ∧ (E '' U).Nonempty ∧ ∀ g ∈ E '' U, ∀ x, 0 < g.continuousProfile x := by
  let E := sobolevDilation ha hM (zero_le_one.trans hs)
  refine ⟨E.isOpenMap U hU, hNonempty.image E, ?_⟩
  rintro _ ⟨f, hf, rfl⟩ x
  rw [continuousProfile_sobolevDilation ha hM hs]
  exact mul_pos ha (hPositive f hf _)

end

end DropFormation.Manuscript.S08.SobolevDilation
