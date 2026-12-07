import DropFormation.Manuscript.AppG.Prop01LabelLift
import Mathlib.Algebra.AddConstMap.Basic
import Mathlib.Algebra.Order.ToIntervalMod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Inverse lift and compact pullback in Proposition G.1

A common lower slope controls the error in the inverses of the physical
lifts. Their exact period shifts extend the one-period convergence to the
line and identify the label and Eulerian pinch-point orbits.
-/

namespace DropFormation.Manuscript.AppG.Prop01InverseLift

open Filter Function MeasureTheory Prop01LabelLift Set
open scoped Topology

/-- The quantitative monotonicity obtained from the common upper height bound. -/
def HasLowerSlope (κ : ℝ) (z : ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, x ≤ y → κ * (y - x) ≤ z y - z x

theorem HasLowerSlope.monotone {κ : ℝ} {z : ℝ → ℝ} (h : HasLowerSlope κ z) (hκ : 0 ≤ κ) :
    Monotone z := fun x y hxy => sub_nonneg.mp
  ((mul_nonneg hκ (sub_nonneg.mpr hxy)).trans (h x y hxy))

theorem HasLowerSlope.strictMono {κ : ℝ} {z : ℝ → ℝ} (h : HasLowerSlope κ z) (hκ : 0 < κ) :
    StrictMono z := fun x y hxy => sub_pos.mp
  ((mul_pos hκ (sub_pos.mpr hxy)).trans_le (h x y hxy.le))

theorem HasLowerSlope.mul_dist_le_dist {κ : ℝ} {z : ℝ → ℝ}
    (h : HasLowerSlope κ z) (hκ : 0 ≤ κ) (x y : ℝ) : κ * dist x y ≤ dist (z x) (z y) := by
  rcases le_total x y with hxy | hyx
  · rw [dist_comm x y, dist_comm (z x) (z y), Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hxy), abs_of_nonneg (sub_nonneg.mpr (h.monotone hκ hxy))]
    exact h x y hxy
  · rw [Real.dist_eq, Real.dist_eq,
      abs_of_nonneg (sub_nonneg.mpr hyx), abs_of_nonneg (sub_nonneg.mpr (h.monotone hκ hyx))]
    exact h y x hyx

theorem continuous_liftDerivative {H : ℝ → ℝ} (hH : Continuous H) (hPos : ∀ x, 0 < H x) :
    Continuous (liftDerivative H) :=
  (hH.pow 2).inv₀ fun x => pow_ne_zero _ (hPos x).ne'

theorem lift_eq_integral_of_height_derivative {H z : ℝ → ℝ}
    (hH : Continuous H) (hPos : ∀ x, 0 < H x)
    (hDeriv : ∀ x, HasDerivAt z (liftDerivative H x) x) (a b : ℝ) :
    z b = z a + ∫ x in a..b, liftDerivative H x := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hDeriv x) ((continuous_liftDerivative hH hPos).intervalIntegrable a b)
  linarith only [h]

theorem lowerSlope_of_height_derivative {H z : ℝ → ℝ} {C : ℝ}
    (hH : Continuous H) (hPos : ∀ x, 0 < H x) (hUpper : ∀ x, H x ≤ C)
    (hDeriv : ∀ x, HasDerivAt z (liftDerivative H x) x) : HasLowerSlope (C ^ 2)⁻¹ z := by
  intro x y hxy
  have hInt : IntervalIntegrable (liftDerivative H) volume x y :=
    (continuous_liftDerivative hH hPos).intervalIntegrable x y
  have h := intervalIntegral.integral_mono hxy intervalIntegrable_const
    hInt
    (fun t => inv_anti₀ (pow_pos (hPos t) 2) (pow_le_pow_left₀ (hPos t).le (hUpper t) 2))
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm] at h
  linarith only [h, lift_eq_integral_of_height_derivative hH hPos hDeriv x y]

theorem lift_shift_int {S L : ℝ} {z : ℝ → ℝ} (h : ∀ x, z (x + S) = z x + L)
    (x : ℝ) (n : ℤ) : z (x + n • S) = z x + n • L := by
  let f : AddConstMap ℝ ℝ S L := ⟨z, h⟩
  exact AddConstMapClass.map_add_zsmul f x n

/-- Extend the representative on a fundamental label interval with the
Eulerian period shift (L). -/
noncomputable def extendLift {S : ℝ} (hS : 0 < S) (A L : ℝ) (z : ℝ → ℝ) (x : ℝ) : ℝ :=
  z (toIcoMod hS A x) + toIcoDiv hS A x • L

theorem extendLift_matches {S : ℝ} (hS : 0 < S) (A L : ℝ) (z : ℝ → ℝ)
    (h : ∀ x, z (x + S) = z x + L) : extendLift hS A L z = z := by
  funext x
  unfold extendLift
  rw [← lift_shift_int h, toIcoMod_add_toIcoDiv_zsmul]

theorem extendLift_shift {S : ℝ} (hS : 0 < S) (A L : ℝ) (z : ℝ → ℝ) (x : ℝ) :
    extendLift hS A L z (x + S) = extendLift hS A L z x + L := by
  unfold extendLift
  rw [show x + S = x + (1 : ℤ) • S by simp, toIcoMod_add_zsmul, toIcoDiv_add_zsmul,
    add_zsmul, one_zsmul, add_assoc]

theorem lift_uniform_from_period {ι : Type*} {l : Filter ι} {z : ι → ℝ → ℝ} {z₀ : ℝ → ℝ}
    {A S L : ℝ} (hS : 0 < S)
    (hShift : ∀ᶠ t in l, ∀ x, z t (x + S) = z t x + L)
    (hLim : TendstoUniformlyOn z z₀ l (Icc A (A + S))) :
    TendstoUniformly z (extendLift hS A L z₀) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hShift, Metric.tendstoUniformlyOn_iff.mp hLim ε hε] with t ht hnear x
  have h := hnear (toIcoMod hS A x) (Ico_subset_Icc_self (toIcoMod_mem_Ico hS A x))
  rw [← congrFun (extendLift_matches hS A L (z t) ht) x]
  simpa only [extendLift, dist_add_right] using h

theorem lowerSlope_of_uniform_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {z : ι → ℝ → ℝ} {Z : ℝ → ℝ} {κ : ℝ}
    (hSlope : ∀ᶠ t in l, HasLowerSlope κ (z t)) (hLim : TendstoUniformly z Z l) :
    HasLowerSlope κ Z := by
  intro x y hxy
  exact ge_of_tendsto ((hLim.tendsto_at y).sub (hLim.tendsto_at x))
    (hSlope.mono fun t h => h x y hxy)

theorem lift_bijective {κ S L : ℝ} {z : ℝ → ℝ} (hκ : 0 < κ) (hS : 0 < S) (hL : 0 < L)
    (hCont : Continuous z) (hSlope : HasLowerSlope κ z)
    (hShift : ∀ x, z (x + S) = z x + L) : Bijective z := by
  refine ⟨(hSlope.strictMono hκ).injective, ?_⟩
  intro y
  have hZ := hShift 0
  rw [zero_add] at hZ
  have hY : toIcoMod hL (z 0) y ∈ Icc (z 0) (z S) := by
    rw [hZ]
    exact Ico_subset_Icc_self (toIcoMod_mem_Ico hL (z 0) y)
  obtain ⟨x, -, hx⟩ := intermediate_value_Icc hS.le hCont.continuousOn hY
  refine ⟨x + toIcoDiv hL (z 0) y • S, ?_⟩
  rw [lift_shift_int hShift, hx, toIcoMod_add_toIcoDiv_zsmul]

theorem inverse_shift {S L : ℝ} {z : ℝ → ℝ} (hBij : Bijective z)
    (hShift : ∀ x, z (x + S) = z x + L) (y : ℝ) : invFun z (y + L) = invFun z y + S := by
  apply hBij.1
  rw [rightInverse_invFun hBij.2 (y + L), hShift, rightInverse_invFun hBij.2 y]

theorem inverse_lipschitz {κ : ℝ} {z : ℝ → ℝ} (hκ : 0 < κ) (hSlope : HasLowerSlope κ z)
    (hSurj : Surjective z) : LipschitzWith (Real.toNNReal κ⁻¹) (invFun z) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hκ.le), ← div_eq_inv_mul, le_div_iff₀ hκ, mul_comm]
  have h := hSlope.mul_dist_le_dist hκ.le (invFun z x) (invFun z y)
  rwa [rightInverse_invFun hSurj x, rightInverse_invFun hSurj y] at h

theorem inverse_uniform_from_common_lower_slope {ι : Type*} {l : Filter ι} {z : ι → ℝ → ℝ}
    {Z : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hSlope : HasLowerSlope κ Z)
    (hSurj : ∀ᶠ t in l, Surjective (z t)) (hSurjLim : Surjective Z)
    (hLim : TendstoUniformly z Z l) : TendstoUniformly (fun t => invFun (z t)) (invFun Z) l := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [hSurj, Metric.tendstoUniformly_iff.mp hLim (κ * ε) (mul_pos hκ hε)] with t ht hnear y
  have hBound := hSlope.mul_dist_le_dist hκ.le (invFun Z y) (invFun (z t) y)
  rw [rightInverse_invFun hSurjLim y] at hBound
  have hy := hnear (invFun (z t) y)
  rw [rightInverse_invFun ht y, dist_comm] at hy
  exact lt_of_mul_lt_mul_left (hBound.trans_lt hy) hκ.le

/-- For lifts given by the integrated derivative with fixed axial gauge,
one-period `L¹` convergence yields both global uniform limits. -/
theorem lift_and_inverse_uniform {ι : Type*} {l : Filter ι} [l.NeBot]
    {z F : ι → ℝ → ℝ} {Flim : ℝ → ℝ} {A S L κ total : ℝ} (hS : 0 < S) (hL : 0 < L) (hκ : 0 < κ)
    (hF : ∀ᶠ t in l, MeasureTheory.IntegrableOn (F t) (Icc A (A + S)))
    (hFlim : MeasureTheory.IntegrableOn Flim (Icc A (A + S)))
    (hConvF : Tendsto (fun t => ∫ x in Icc A (A + S), ‖F t x - Flim x‖) l (𝓝 0))
    (hCont : ∀ᶠ t in l, Continuous (z t))
    (hFTC : ∀ᶠ t in l, ∀ x ∈ Icc A (A + S), z t x = z t A + ∫ u in A..x, F t u)
    (hMean : ∀ᶠ t in l, (∫ x in A..(A + S), z t x) = total)
    (hSlope : ∀ᶠ t in l, HasLowerSlope κ (z t))
    (hShift : ∀ᶠ t in l, ∀ x, z t (x + S) = z t x + L) :
    ∃ Z : ℝ → ℝ, Continuous Z ∧ HasLowerSlope κ Z ∧ Bijective Z ∧
      (∀ x, Z (x + S) = Z x + L) ∧ TendstoUniformly z Z l ∧
      TendstoUniformly (fun t => invFun (z t)) (invFun Z) l := by
  have hFundamental : TendstoUniformlyOn z (liftWithPeriodIntegral A (A + S) total Flim) l
      (Icc A (A + S)) := by
    have hAS : A < A + S := lt_add_of_pos_right A hS
    apply (liftWithPeriodIntegral_uniform hAS hF hFlim hConvF).congr
    filter_upwards [hF, hFTC, hMean] with t hf hftc hmean
    exact (lift_eq_liftWithPeriodIntegral hAS hf hftc hmean).symm
  let Z := extendLift hS A L (Prop01LabelLift.liftWithPeriodIntegral A (A + S) total Flim)
  have hZ : TendstoUniformly z Z l := lift_uniform_from_period hS hShift hFundamental
  have hZCont := hZ.continuous hCont.frequently
  have hZSlope := lowerSlope_of_uniform_limit hSlope hZ
  have hZShift := extendLift_shift hS A L (Prop01LabelLift.liftWithPeriodIntegral A (A + S) total Flim)
  have hZBij := lift_bijective hκ hS hL hZCont hZSlope hZShift
  have hSurj : ∀ᶠ t in l, Surjective (z t) := by
    filter_upwards [hCont, hSlope, hShift] with t hct hst hpt
    exact (lift_bijective hκ hS hL hct hst hpt).2
  exact ⟨Z, hZCont, hZSlope, hZBij, hZShift, hZ,
    inverse_uniform_from_common_lower_slope hκ hZSlope hSurj hZBij.2 hZ⟩

theorem lift_and_inverse_uniform_of_height {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] [l.NeBot]
    {z H : ι → ℝ → ℝ} {Hlim : ℝ → ℝ} {S L C c p total : ℝ}
    (hS : 0 < S) (hL : 0 < L) (hC : 0 < C) (hc : 0 < c) (hp : 2 < p)
    (hH : ∀ᶠ t in l, Continuous (H t)) (hHlim : Continuous Hlim)
    (hPos : ∀ᶠ t in l, ∀ x, 0 < H t x) (hUpper : ∀ᶠ t in l, ∀ x, H t x ≤ C)
    (hLower : ∀ᶠ t in l, ∀ x ∈ Icc (-(S / 2)) (S / 2), c * |x| ^ (1 / p : ℝ) ≤ H t x)
    (hLim : ∀ x ∈ Icc (-(S / 2)) (S / 2), Tendsto (fun t => H t x) l (𝓝 (Hlim x)))
    (hDeriv : ∀ᶠ t in l, ∀ x, HasDerivAt (z t) (liftDerivative (H t) x) x)
    (hMean : ∀ᶠ t in l, (∫ x in (-(S / 2))..(S / 2), z t x) = total)
    (hShift : ∀ᶠ t in l, ∀ x, z t (x + S) = z t x + L) :
    ∃ Z : ℝ → ℝ, Continuous Z ∧ HasLowerSlope (C ^ 2)⁻¹ Z ∧ Bijective Z ∧
      (∀ x, Z (x + S) = Z x + L) ∧ TendstoUniformly z Z l ∧
      TendstoUniformly (fun t => invFun (z t)) (invFun Z) l := by
  obtain ⟨hFlim, hF, hConvF⟩ := liftDerivative_L1_tendsto (show 0 ≤ S / 2 by positivity) hc hp
    (hH.mono fun _ ht => ht.measurable.aemeasurable) hHlim.measurable.aemeasurable hLower hLim
  have hA : -(S / 2) + S = S / 2 := by ring
  have hCont : ∀ᶠ t in l, Continuous (z t) :=
    hDeriv.mono fun _ ht => continuous_iff_continuousAt.mpr fun x => (ht x).continuousAt
  have hFTC : ∀ᶠ t in l, ∀ x ∈ Icc (-(S / 2)) (-(S / 2) + S),
      z t x = z t (-(S / 2)) + ∫ u in (-(S / 2))..x, liftDerivative (H t) u := by
    filter_upwards [hH, hPos, hDeriv] with t hcH hpH hdt x _
    exact lift_eq_integral_of_height_derivative hcH hpH hdt (-(S / 2)) x
  have hSlope : ∀ᶠ t in l, HasLowerSlope (C ^ 2)⁻¹ (z t) := by
    filter_upwards [hH, hPos, hUpper, hDeriv] with t hcH hpH huH hdt
    exact lowerSlope_of_height_derivative hcH hpH huH hdt
  have hκ : 0 < (C ^ 2)⁻¹ := by positivity
  exact lift_and_inverse_uniform (A := -(S / 2)) hS hL hκ (by simpa only [hA] using hF)
    (by simpa only [hA] using hFlim) (by simpa only [hA] using hConvF) hCont hFTC
    (by simpa only [hA] using hMean) hSlope hShift

/-- A uniform bound on the late physical-time derivative gives the uniform
limit of the label heights at the terminal time. -/
theorem height_uniform_of_bounded_time_derivative {H Ht : ℝ → ℝ → ℝ} {a T M : ℝ}
    (haT : a < T) (hM : 0 ≤ M) (hH : ∀ t ∈ Ioo a T, Continuous (H t))
    (hDeriv : ∀ t ∈ Ioo a T, ∀ x, HasDerivAt (fun u => H u x) (Ht t x) t)
    (hBound : ∀ t ∈ Ioo a T, ∀ x, |Ht t x| ≤ M) :
    ∃ Hlim : ℝ → ℝ, Continuous Hlim ∧ TendstoUniformly H Hlim (𝓝[<] T) := by
  have hL (x : ℝ) : LipschitzOnWith (Real.toNNReal M) (fun t => H t x) (Ioo a T) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    rw [Real.coe_toNNReal _ hM, dist_eq_norm, dist_eq_norm]
    exact (convex_Ioo a T).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hDeriv t ht x).hasDerivWithinAt)
      (fun t ht => by simpa only [Real.norm_eq_abs] using hBound t ht x) hv hu
  choose g hLip hAgree using fun x => (hL x).extend_real
  let Hlim := fun x => g x T
  have hTime : ∀ᶠ t in 𝓝[<] T, t ∈ Ioo a T := Ioo_mem_nhdsLT haT
  have hUni : TendstoUniformly H Hlim (𝓝[<] T) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    have hM₁ : 0 < M + 1 := add_pos_of_nonneg_of_pos hM zero_lt_one
    have hδ : 0 < ε / (M + 1) := div_pos hε hM₁
    filter_upwards [hTime, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds T hδ)] with t ht hb x
    have hbt : dist T t < ε / (M + 1) := by rwa [dist_comm]
    calc
      dist (Hlim x) (H t x) ≤ M * dist T t := by
        change dist (g x T) (H t x) ≤ _
        have hEq : H t x = g x t := hAgree x ht
        rw [hEq]
        simpa only [Real.coe_toNNReal _ hM] using (hLip x).dist_le_mul T t
      _ ≤ (M + 1) * dist T t :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < (M + 1) * (ε / (M + 1)) := mul_lt_mul_of_pos_left hbt hM₁
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hM₁.ne']
  exact ⟨Hlim, hUni.continuous (hTime.mono hH).frequently, hUni⟩

/-- The lifts of the distinguished point to the real line. -/
def periodicOrbit (p x : ℝ) : Set ℝ := range (fun n : ℤ => x + n • p)

theorem isClosed_periodicOrbit (p x : ℝ) : IsClosed (periodicOrbit p x) := by
  have h := (isClosedMap_add_left x).comp
    ((isClosedMap_smul₀ (E := ℝ) p).comp Int.isClosedEmbedding_coe_real.isClosedMap)
  have hEq : (fun n : ℤ => x + n • p) = (x + ·) ∘ (p • ·) ∘ ((↑) : ℤ → ℝ) := by
    funext n
    simp only [Function.comp_apply, zsmul_eq_mul, smul_eq_mul, mul_comm]
  unfold periodicOrbit
  rw [hEq]
  exact h.isClosed_range

theorem height_limit_positive_off_periodicOrbit {ι : Type*} {l : Filter ι} [l.NeBot]
    {H : ι → ℝ → ℝ} {Hlim : ℝ → ℝ} {S c p : ℝ}
    (hS : 0 < S) (hc : 0 < c) (hPeriodic : ∀ᶠ t in l, ∀ x, H t (x + S) = H t x)
    (hLower : ∀ᶠ t in l, ∀ x ∈ Icc (-(S / 2)) (S / 2), c * |x| ^ (1 / p : ℝ) ≤ H t x)
    (hLim : TendstoUniformly H Hlim l) : ∀ x ∉ periodicOrbit S 0, 0 < Hlim x := by
  have hPer (x : ℝ) : Hlim (x + S) = Hlim x :=
    tendsto_nhds_unique (hLim.tendsto_at (x + S)) <|
      (hLim.tendsto_at x).congr' (hPeriodic.mono fun _ ht => (ht x).symm)
  intro x hx
  let r := toIcoMod hS (-(S / 2)) x
  let n := toIcoDiv hS (-(S / 2)) x
  have hRep : r + n • S = x := toIcoMod_add_toIcoDiv_zsmul hS (-(S / 2)) x
  have hr : r ∈ Icc (-(S / 2)) (S / 2) := by
    simpa only [show -(S / 2) + S = S / 2 by ring] using
      Ico_subset_Icc_self (toIcoMod_mem_Ico hS (-(S / 2)) x)
  have hr₀ : r ≠ 0 := by
    intro h
    apply hx
    exact ⟨n, by simpa only [h, zero_add] using hRep⟩
  have hLowerLim : c * |r| ^ (1 / p : ℝ) ≤ Hlim r :=
    ge_of_tendsto (hLim.tendsto_at r) (hLower.mono fun _ ht => ht r hr)
  have hShift : ∀ t, Hlim (t + S) = Hlim t + 0 := by
    intro t
    rw [add_zero, hPer]
  calc
    0 < c * |r| ^ (1 / p : ℝ) := mul_pos hc (Real.rpow_pos_of_pos (abs_pos.mpr hr₀) _)
    _ ≤ Hlim r := hLowerLim
    _ = Hlim x := by rw [← hRep, lift_shift_int hShift, smul_zero, add_zero]

theorem inverse_image_away_from_orbit {S L sStar : ℝ} {Z : ℝ → ℝ} (hBij : Bijective Z)
    (hShift : ∀ x, Z (x + S) = Z x + L) {K : Set ℝ}
    (hK : K ⊆ (periodicOrbit L (Z sStar))ᶜ) :
    invFun Z '' K ⊆ (periodicOrbit S sStar)ᶜ := by
  rintro x ⟨y, hy, rfl⟩ hx
  obtain ⟨n, hn⟩ := hx
  apply hK hy
  refine ⟨n, ?_⟩
  change sStar + n • S = invFun Z y at hn
  change Z sStar + n • L = y
  rw [← lift_shift_int hShift, hn, rightInverse_invFun hBij.2 y]

theorem compact_inverse_pullback {ι : Type*} {l : Filter ι} {g : ι → ℝ → ℝ} {G : ℝ → ℝ}
    {K bad : Set ℝ} (hK : IsCompact K) (hBad : IsClosed bad) (hG : Continuous G)
    (hAway : G '' K ⊆ badᶜ) (hLim : TendstoUniformlyOn g G l K) :
    ∃ J : Set ℝ, IsCompact J ∧ J ⊆ badᶜ ∧ G '' K ⊆ J ∧ (∀ᶠ t in l, g t '' K ⊆ J) := by
  have hImage : IsCompact (G '' K) := hK.image hG
  obtain ⟨δ, hδ, hJ⟩ := hImage.exists_cthickening_subset_open hBad.isOpen_compl hAway
  refine ⟨Metric.cthickening δ (G '' K), hImage.cthickening, hJ, Metric.self_subset_cthickening _, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLim δ hδ] with t hNear
  rintro x ⟨y, hy, rfl⟩
  exact Metric.mem_cthickening_of_dist_le _ (G y) δ (G '' K) ⟨y, hy, rfl⟩ <|
    (dist_comm _ _).trans_le (hNear y hy).le

theorem uniform_height_in_inverse_coordinates {ι : Type*} {l : Filter ι}
    {H g : ι → ℝ → ℝ} {Hlim G : ℝ → ℝ} {J K : Set ℝ}
    (hJ : IsCompact J) (hHCont : ContinuousOn Hlim J)
    (hMap : G '' K ⊆ J) (hMapLate : ∀ᶠ t in l, g t '' K ⊆ J)
    (hH : TendstoUniformlyOn H Hlim l J) (hg : TendstoUniformlyOn g G l K) :
    TendstoUniformlyOn (fun t x => H t (g t x)) (Hlim ∘ G) l K := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hNear⟩ := Metric.uniformContinuousOn_iff.mp
    (hJ.uniformContinuousOn_of_continuous hHCont) (ε / 2) (half_pos hε)
  filter_upwards [hMapLate, Metric.tendstoUniformlyOn_iff.mp hg δ hδ,
    Metric.tendstoUniformlyOn_iff.mp hH (ε / 2) (half_pos hε)] with t hMt hgt hHt x hx
  have hx₁ : G x ∈ J := hMap ⟨x, hx, rfl⟩
  have hx₂ : g t x ∈ J := hMt ⟨x, hx, rfl⟩
  change dist (Hlim (G x)) (H t (g t x)) < ε
  exact (dist_triangle _ (Hlim (g t x)) _).trans_lt <|
    (add_lt_add (hNear _ hx₁ _ hx₂ (hgt x hx)) (hHt _ hx₂)).trans_eq (add_halves ε)

/-- Any compact Eulerian set away from the pinch images is pulled back to
one compact exterior set for all sufficiently late times. The uniform
height limit is positive there whenever the label limit is positive off
the singular orbit. -/
theorem exterior_compact_height_limit {ι : Type*} {l : Filter ι} {z H : ι → ℝ → ℝ}
    {Z Hlim : ℝ → ℝ} {κ S L sStar : ℝ} {K : Set ℝ} (hκ : 0 < κ)
    (hK : IsCompact K) (hAway : K ⊆ (periodicOrbit L (Z sStar))ᶜ)
    (hBij : Bijective Z) (hSlope : HasLowerSlope κ Z) (hShift : ∀ x, Z (x + S) = Z x + L)
    (hInv : TendstoUniformly (fun t => invFun (z t)) (invFun Z) l)
    (hH : TendstoUniformly H Hlim l) (hHCont : Continuous Hlim)
    (hPos : ∀ x ∉ periodicOrbit S sStar, 0 < Hlim x) :
    ∃ J : Set ℝ, IsCompact J ∧ J ⊆ (periodicOrbit S sStar)ᶜ ∧
      invFun Z '' K ⊆ J ∧ (∀ᶠ t in l, invFun (z t) '' K ⊆ J) ∧
      TendstoUniformlyOn (fun t x => H t (invFun (z t) x)) (Hlim ∘ invFun Z) l K ∧
      (∀ x ∈ K, 0 < Hlim (invFun Z x)) := by
  have hG := (inverse_lipschitz hκ hSlope hBij.2).continuous
  have hPull := inverse_image_away_from_orbit hBij hShift hAway
  have hInvK := hInv.tendstoUniformlyOn (s := K)
  obtain ⟨J, hJ, hJOff, hJLim, hJLate⟩ :=
    compact_inverse_pullback hK (isClosed_periodicOrbit S sStar) hG hPull hInvK
  refine ⟨J, hJ, hJOff, hJLim, hJLate, ?_, ?_⟩
  · exact uniform_height_in_inverse_coordinates hJ hHCont.continuousOn hJLim hJLate
      hH.tendstoUniformlyOn hInvK
  · exact fun x hx => hPos _ (hJOff (hJLim ⟨x, hx, rfl⟩))

end DropFormation.Manuscript.AppG.Prop01InverseLift
