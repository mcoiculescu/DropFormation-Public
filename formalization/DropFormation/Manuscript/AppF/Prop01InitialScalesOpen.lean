import DropFormation.Manuscript.AppF.Prop01ModelNeckMargins

/-!
# Continuity of the initial minimum and curvature scale

The slope signs at the two crossings and the positive curvature on the
central interval give quantitative bounds for the three moving points.
The uniform Sobolev estimates control evaluations at those points. The
inverse-area factor gives the curvature and scale in volume labels.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF

open Set
open scoped ContDiff NNReal

/-- A uniform positive derivative controls the displacement between any
two arguments by the difference of their values. -/
theorem abs_sub_le_abs_image_sub_div_of_deriv_ge {f : ℝ → ℝ} {a b κ x y : ℝ}
    (hf : Differentiable ℝ f) (hκ : 0 < κ)
    (hSlope : ∀ t ∈ Icc a b, κ ≤ deriv f t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) :
    |y - x| ≤ |f y - f x| / κ := by
  have hSec := (convex_Icc a b).mul_sub_le_image_sub_of_le_deriv
    hf.continuous.continuousOn hf.differentiableOn
    (fun t ht => hSlope t (interior_subset ht))
  apply (le_div_iff₀ hκ).mpr
  rcases le_total x y with hxy | hyx
  · rw [abs_of_nonneg (sub_nonneg.mpr hxy), mul_comm]
    exact (hSec x hx y hy hxy).trans (le_abs_self _)
  · rw [abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub, mul_comm]
    calc
      κ * (x - y) ≤ f x - f y := hSec y hy x hx hyx
      _ = -(f y - f x) := by ring
      _ ≤ |f y - f x| := neg_le_abs _

/-- The displacement of critical points is bounded by the derivative
error at the perturbed point, divided by the reference curvature floor. -/
theorem criticalPoint_displacement_le {f g : ℝ → ℝ} {a b κ x y : ℝ}
    (hf : ContDiff ℝ 2 f) (hκ : 0 < κ)
    (hCurv : ∀ t ∈ Icc a b, κ ≤ deriv (deriv f) t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hfx : deriv f x = 0) (hgy : deriv g y = 0) :
    |y - x| ≤ |deriv g y - deriv f y| / κ := by
  have h := abs_sub_le_abs_image_sub_div_of_deriv_ge
    hf.differentiable_deriv_two hκ hCurv hx hy
  simpa only [hfx, hgy, sub_zero, zero_sub, abs_neg] using h

/-- The displacement of crossings on an ascending side is bounded by the
height error at the perturbed crossing. -/
theorem ascendingCrossing_displacement_le {f g : ℝ → ℝ} {a b κ x y c : ℝ}
    (hf : Differentiable ℝ f) (hκ : 0 < κ)
    (hSlope : ∀ t ∈ Icc a b, κ ≤ deriv f t)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hfx : f x = c) (hgy : g y = c) :
    |y - x| ≤ |g y - f y| / κ := by
  have h := abs_sub_le_abs_image_sub_div_of_deriv_ge hf hκ hSlope hx hy
  rwa [hfx, abs_sub_comm (f y) c, ← hgy] at h

/-- The same displacement estimate on a descending side. -/
theorem descendingCrossing_displacement_le {f g : ℝ → ℝ} {a b κ x y c : ℝ}
    (hf : Differentiable ℝ f) (hκ : 0 < κ)
    (hSlope : ∀ t ∈ Icc a b, deriv f t ≤ -κ)
    (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
    (hfx : f x = c) (hgy : g y = c) :
    |y - x| ≤ |g y - f y| / κ := by
  have hNegSlope : ∀ t ∈ Icc a b, κ ≤ deriv (-f) t := by
    intro t ht
    rw [deriv.neg]
    linarith [hSlope t ht]
  have h := abs_sub_le_abs_image_sub_div_of_deriv_ge hf.neg hκ hNegSlope hx hy
  change |y - x| ≤ |-f y - (-f x)| / κ at h
  rwa [hfx, show -f y - (-c) = c - f y by ring, ← hgy] at h

private theorem eleven_threshold {s : ℝ} (hs : 23 / 2 < s) :
    ((11 : ℕ) : ℝ) + 1 / 2 < s := by
  simpa only [show ((11 : ℕ) : ℝ) + 1 / 2 = 23 / 2 by norm_num] using hs

private theorem jet_two_eq_deriv_deriv {L : ℝ} (f : AddCircle L → ℝ) :
    circleJet L 2 f = deriv (deriv (liftCircle L f)) := by
  unfold circleJet
  rw [show (2 : ℕ) = 1 + 1 by norm_num, iteratedDeriv_succ, iteratedDeriv_one]

/-- Up to order eleven, evaluation is jointly continuous in periodic
Sobolev data and in the axial point. -/
theorem continuous_sobolevJet_eval {L s : ℝ} [Fact (0 < L)] {j : ℕ}
    (hs : 23 / 2 < s) (hj : j ≤ 11) :
    Continuous (fun p : PeriodicSobolev L s × ℝ => circleJet L j p.1.continuousProfile p.2) := by
  rw [continuous_iff_continuousAt]
  intro p
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  have hp : Continuous (circleJet L j p.1.continuousProfile) :=
    (p.1.contDiff_continuousProfile_lift 11 (eleven_threshold hs)).continuous_iteratedDeriv j
      (by exact_mod_cast hj)
  have hpAt : ContinuousAt (circleJet L j p.1.continuousProfile) p.2 := hp.continuousAt
  obtain ⟨d, hd, hPoint⟩ := Metric.continuousAt_iff.mp hpAt (ε / 2) (half_pos hε)
  let C := PeriodicSobolev.uniformJetConstant L s 11 (eleven_threshold hs)
  have hC : 0 ≤ C := norm_nonneg _
  have hDen : 0 < C + 1 := by linarith
  refine ⟨min d (ε / 2 / (C + 1)), lt_min hd (div_pos (half_pos hε) hDen), ?_⟩
  intro q hq
  rw [Prod.dist_eq] at hq
  have hQ₁ : dist q.1 p.1 < ε / 2 / (C + 1) :=
    (le_max_left _ _).trans_lt (hq.trans_le (min_le_right _ _))
  have hQ₂ : dist q.2 p.2 < d := (le_max_right _ _).trans_lt (hq.trans_le (min_le_left _ _))
  have hWeight : C * dist q.1 p.1 < ε / 2 := calc
    _ ≤ (C + 1) * dist q.1 p.1 := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    _ < _ := by rw [mul_comm]; exact (lt_div_iff₀ hDen).mp hQ₁
  have hData : dist (circleJet L j q.1.continuousProfile q.2)
      (circleJet L j p.1.continuousProfile q.2) < ε / 2 := by
    rw [Real.dist_eq]
    exact (PeriodicSobolev.abs_jet_profile_sub_le q.1 p.1 j 11 hj
      (eleven_threshold hs) q.2).trans_lt hWeight
  have hMove := hPoint hQ₂
  have hSum : dist (circleJet L j q.1.continuousProfile q.2)
      (circleJet L j p.1.continuousProfile q.2) +
        dist (circleJet L j p.1.continuousProfile q.2)
          (circleJet L j p.1.continuousProfile p.2) < ε := by
    linarith only [hData, hMove]
  exact (dist_triangle _ (circleJet L j p.1.continuousProfile q.2) _).trans_lt
    hSum

/-- The geometry and common strict quantitative bounds used to define the
initial minimum and both crossings on one local class. -/
structure InitialNeckConditions (h : ℝ → ℝ) (c κ A a l r b B : ℝ) : Prop where
  positive : ∀ x ∈ Icc l r, 0 < h x
  descending : ∀ x ∈ Icc a l, deriv h x ≤ -κ
  ascending : ∀ x ∈ Icc r b, κ ≤ deriv h x
  convex_center : ∀ x ∈ Icc l r, κ ≤ deriv (deriv h) x
  exterior : ∀ x ∈ Icc A B, x ≤ a ∨ b ≤ x → c + κ ≤ h x
  geometry : ∃ xLeft xMin xRight, SingleNeck h c A a l r b B xLeft xMin xRight

/-- Periodic Sobolev profiles whose neck uses common reference intervals. -/
abbrev InitialNeckClass (L s c κ A a l r b B : ℝ) [Fact (0 < L)] :=
  {f : PeriodicSobolev L s //
    InitialNeckConditions (liftCircle L f.continuousProfile) c κ A a l r b B}

namespace InitialNeckClass

variable {L s c κ A a l r b B : ℝ} [Fact (0 < L)]

/-- The left crossing in the common descending interval. -/
def leftCrossing (f : InitialNeckClass L s c κ A a l r b B) : ℝ :=
  f.property.geometry.choose

/-- The critical point in the common central interval. -/
def minPoint (f : InitialNeckClass L s c κ A a l r b B) : ℝ :=
  f.property.geometry.choose_spec.choose

/-- The right crossing in the common ascending interval. -/
def rightCrossing (f : InitialNeckClass L s c κ A a l r b B) : ℝ :=
  f.property.geometry.choose_spec.choose_spec.choose

theorem singleNeck (f : InitialNeckClass L s c κ A a l r b B) :
    SingleNeck (liftCircle L f.val.continuousProfile) c A a l r b B
      f.leftCrossing f.minPoint f.rightCrossing :=
  f.property.geometry.choose_spec.choose_spec.choose_spec

/-- A common Lipschitz constant for all three neck points. -/
def pointLipschitzConstant (L s κ : ℝ) [Fact (0 < L)] (hs : 23 / 2 < s) (hκ : 0 < κ) : ℝ≥0 :=
  ⟨PeriodicSobolev.uniformJetConstant L s 11 (eleven_threshold hs) / κ,
    div_nonneg (norm_nonneg _) hκ.le⟩

private theorem lipschitzWith_of_displacement (hs : 23 / 2 < s) (hκ : 0 < κ)
    {j : ℕ} (hj : j ≤ 11) {point : InitialNeckClass L s c κ A a l r b B → ℝ}
    (hPoint : ∀ f g, |point g - point f| ≤
      |circleJet L j g.val.continuousProfile (point g) -
        circleJet L j f.val.continuousProfile (point g)| / κ) :
    LipschitzWith (pointLipschitzConstant L s κ hs hκ) point := by
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro g f
  rw [Real.dist_eq]
  change |point g - point f| ≤
    PeriodicSobolev.uniformJetConstant L s 11 (eleven_threshold hs) / κ * dist g.val f.val
  calc
    _ ≤ |circleJet L j g.val.continuousProfile (point g) -
        circleJet L j f.val.continuousProfile (point g)| / κ := hPoint f g
    _ ≤ (PeriodicSobolev.uniformJetConstant L s 11 (eleven_threshold hs) * dist g.val f.val) / κ :=
      div_le_div_of_nonneg_right (PeriodicSobolev.abs_jet_profile_sub_le g.val f.val j 11 hj
        (eleven_threshold hs) (point g)) hκ.le
    _ = _ := by ring

theorem lipschitzWith_minPoint (hs : 23 / 2 < s) (hκ : 0 < κ) :
    LipschitzWith (pointLipschitzConstant L s κ hs hκ)
      (minPoint : InitialNeckClass L s c κ A a l r b B → ℝ) := by
  apply lipschitzWith_of_displacement hs hκ (j := 1) (by decide)
  intro f g
  have h := criticalPoint_displacement_le
    (f := liftCircle L f.val.continuousProfile) (g := liftCircle L g.val.continuousProfile)
    (f.val.contDiff_continuousProfile_lift 2 (by norm_num; linarith)) hκ f.property.convex_center
    (Ioo_subset_Icc_self f.singleNeck.min_window) (Ioo_subset_Icc_self g.singleNeck.min_window)
    f.singleNeck.min_critical g.singleNeck.min_critical
  simpa only [circleJet, iteratedDeriv_one] using h

theorem lipschitzWith_leftCrossing (hs : 23 / 2 < s) (hκ : 0 < κ) :
    LipschitzWith (pointLipschitzConstant L s κ hs hκ)
      (leftCrossing : InitialNeckClass L s c κ A a l r b B → ℝ) := by
  apply lipschitzWith_of_displacement hs hκ (j := 0) (by decide)
  intro f g
  have hf : Differentiable ℝ (liftCircle L f.val.continuousProfile) :=
    (f.val.contDiff_eleven_continuousProfile_lift hs).differentiable (by norm_num)
  have h := descendingCrossing_displacement_le
    (g := liftCircle L g.val.continuousProfile) hf hκ f.property.descending
    (Ioo_subset_Icc_self f.singleNeck.left_window) (Ioo_subset_Icc_self g.singleNeck.left_window)
    f.singleNeck.left_level g.singleNeck.left_level
  simpa only [circleJet, iteratedDeriv_zero] using h

theorem lipschitzWith_rightCrossing (hs : 23 / 2 < s) (hκ : 0 < κ) :
    LipschitzWith (pointLipschitzConstant L s κ hs hκ)
      (rightCrossing : InitialNeckClass L s c κ A a l r b B → ℝ) := by
  apply lipschitzWith_of_displacement hs hκ (j := 0) (by decide)
  intro f g
  have hf : Differentiable ℝ (liftCircle L f.val.continuousProfile) :=
    (f.val.contDiff_eleven_continuousProfile_lift hs).differentiable (by norm_num)
  have h := ascendingCrossing_displacement_le
    (g := liftCircle L g.val.continuousProfile) hf hκ f.property.ascending
    (Ioo_subset_Icc_self f.singleNeck.right_window) (Ioo_subset_Icc_self g.singleNeck.right_window)
    f.singleNeck.right_level g.singleNeck.right_level
  simpa only [circleJet, iteratedDeriv_zero] using h

/-- The moving minimum height in the physical coordinate. -/
def minHeight (f : InitialNeckClass L s c κ A a l r b B) : ℝ :=
  liftCircle L f.val.continuousProfile f.minPoint

/-- The moving Eulerian second derivative at the minimum. -/
def axialCurvature (f : InitialNeckClass L s c κ A a l r b B) : ℝ :=
  deriv (deriv (liftCircle L f.val.continuousProfile)) f.minPoint

/-- The curvature scale of the initial data in volume labels, expressed
using the Eulerian derivative at the minimum. -/
def curvatureScale (f : InitialNeckClass L s c κ A a l r b B)
    (δ : ℝ) (hδ : 2 < δ) : ℝ :=
  Real.sqrt (f.minHeight ^ 5 * deriv (deriv (Similarity.profile δ hδ)) 0 / f.axialCurvature)

theorem minHeight_pos (f : InitialNeckClass L s c κ A a l r b B) : 0 < f.minHeight :=
  f.property.positive _ (Ioo_subset_Icc_self f.singleNeck.min_window)

theorem axialCurvature_ge (f : InitialNeckClass L s c κ A a l r b B) : κ ≤ f.axialCurvature :=
  f.property.convex_center _ (Ioo_subset_Icc_self f.singleNeck.min_window)

theorem continuous_minHeight (hs : 23 / 2 < s) (hκ : 0 < κ) :
    Continuous (minHeight : InitialNeckClass L s c κ A a l r b B → ℝ) := by
  have hPair : Continuous (fun f : InitialNeckClass L s c κ A a l r b B => (f.val, f.minPoint)) :=
    continuous_subtype_val.prodMk (lipschitzWith_minPoint hs hκ).continuous
  refine ((continuous_sobolevJet_eval (L := L) hs (j := 0) (by decide)).comp hPair).congr ?_
  intro f
  change circleJet L 0 f.val.continuousProfile f.minPoint = f.minHeight
  simp only [circleJet, iteratedDeriv_zero, minHeight]

theorem continuous_axialCurvature (hs : 23 / 2 < s) (hκ : 0 < κ) :
    Continuous (axialCurvature : InitialNeckClass L s c κ A a l r b B → ℝ) := by
  have hPair : Continuous (fun f : InitialNeckClass L s c κ A a l r b B => (f.val, f.minPoint)) :=
    continuous_subtype_val.prodMk (lipschitzWith_minPoint hs hκ).continuous
  refine ((continuous_sobolevJet_eval (L := L) hs (j := 2) (by decide)).comp hPair).congr ?_
  intro f
  change circleJet L 2 f.val.continuousProfile f.minPoint = f.axialCurvature
  simp only [jet_two_eq_deriv_deriv, axialCurvature]

private theorem profile_zero_curvature_pos (δ : ℝ) (hδ : 2 < δ) :
    0 < deriv (deriv (Similarity.profile δ hδ)) 0 := by
  rw [Similarity.profile_curvature]
  exact mul_pos (by norm_num) (Real.rpow_pos_of_pos (by linarith) _)

theorem curvatureScale_pos (f : InitialNeckClass L s c κ A a l r b B)
    (hκ : 0 < κ) (δ : ℝ) (hδ : 2 < δ) : 0 < f.curvatureScale δ hδ :=
  Real.sqrt_pos.mpr (div_pos
    (mul_pos (pow_pos f.minHeight_pos 5) (profile_zero_curvature_pos δ hδ))
    (hκ.trans_le f.axialCurvature_ge))

theorem continuous_curvatureScale (hs : 23 / 2 < s) (hκ : 0 < κ) (δ : ℝ) (hδ : 2 < δ) :
    Continuous (fun f : InitialNeckClass L s c κ A a l r b B => f.curvatureScale δ hδ) := by
  have hNumerator : Continuous (fun f : InitialNeckClass L s c κ A a l r b B =>
      f.minHeight ^ 5 * deriv (deriv (Similarity.profile δ hδ)) 0) :=
    (continuous_minHeight hs hκ).pow 5 |>.mul continuous_const
  exact Real.continuous_sqrt.comp (hNumerator.div (continuous_axialCurvature hs hκ)
    (fun f => (hκ.trans_le f.axialCurvature_ge).ne'))

/-- The strict scale inequalities of Proposition F.1 define an open
condition on the common class. -/
theorem isOpen_scaleRatio_between (hs : 23 / 2 < s) (hκ : 0 < κ) (δ : ℝ)
    (hδ : 2 < δ) (lo hi : ℝ) :
    IsOpen {f : InitialNeckClass L s c κ A a l r b B |
      lo < f.minHeight ^ δ / f.curvatureScale δ hδ ∧
        f.minHeight ^ δ / f.curvatureScale δ hδ < hi} := by
  have hPow : Continuous (fun f : InitialNeckClass L s c κ A a l r b B => f.minHeight ^ δ) :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ δ)).comp (continuous_minHeight hs hκ)
  have hRatio := hPow.div (continuous_curvatureScale hs hκ δ hδ)
    (fun f => (f.curvatureScale_pos hκ δ hδ).ne')
  exact (isOpen_lt continuous_const hRatio).inter (isOpen_lt hRatio continuous_const)

end InitialNeckClass

/-- At a critical point, passing to the volume label divides the graph
curvature by the fourth power of the radius. The input derivative of
the inverse is the static version of the inverse-area law in Proposition 2.1. -/
theorem labelCurvature_at_critical_of_inverseArea {h Z : ℝ → ℝ} {s₀ : ℝ}
    (hh : ContDiff ℝ 2 h)
    (hZ : ∀ q, HasDerivAt Z ((h (Z q) ^ (2 : ℕ))⁻¹) q)
    (hPos : 0 < h (Z s₀)) (hCrit : deriv h (Z s₀) = 0) :
    deriv (deriv (h ∘ Z)) s₀ = deriv (deriv h) (Z s₀) / h (Z s₀) ^ 4 := by
  let v := h ∘ Z
  have hDiff : Differentiable ℝ h := hh.differentiable (by norm_num)
  have hDDiff : Differentiable ℝ (deriv h) := hh.differentiable_deriv_two
  have hSlope : deriv v = fun q => deriv h (Z q) * (v q ^ 2)⁻¹ :=
    funext fun q => ((hDiff (Z q)).hasDerivAt.comp q (hZ q)).deriv
  have hFirst : HasDerivAt (fun q => deriv h (Z q))
      (deriv (deriv h) (Z s₀) * (v s₀ ^ 2)⁻¹) s₀ :=
    (hDDiff (Z s₀)).hasDerivAt.comp s₀ (hZ s₀)
  have hVDiff : DifferentiableAt ℝ v s₀ :=
    ((hDiff (Z s₀)).hasDerivAt.comp s₀ (hZ s₀)).differentiableAt
  have hInv : DifferentiableAt ℝ (fun q => (v q ^ 2)⁻¹) s₀ :=
    (hVDiff.pow 2).inv (pow_ne_zero 2 hPos.ne')
  change deriv (deriv v) s₀ = _
  rw [hSlope, (hFirst.fun_mul hInv.hasDerivAt).deriv]
  change deriv (deriv h) (Z s₀) * (v s₀ ^ 2)⁻¹ * (v s₀ ^ 2)⁻¹ +
    deriv h (Z s₀) * deriv (fun q => (v q ^ 2)⁻¹) s₀ = deriv (deriv h) (Z s₀) / v s₀ ^ 4
  rw [hCrit, zero_mul, add_zero, div_eq_mul_inv, mul_assoc, ← mul_inv_rev, ← pow_add]

namespace InitialNeckClass

variable {L s c κ A a l r b B : ℝ} [Fact (0 < L)]

/-- The Eulerian expression for the scale satisfies the manuscript's exact
curvature normalization in an unnormalized volume label. -/
theorem curvatureScale_sq_eq_label {f : InitialNeckClass L s c κ A a l r b B}
    (hs : 23 / 2 < s) (hκ : 0 < κ) (δ : ℝ) (hδ : 2 < δ)
    {Z : ℝ → ℝ} {s₀ : ℝ}
    (hZ : ∀ q, HasDerivAt Z ((liftCircle L f.val.continuousProfile (Z q) ^ (2 : ℕ))⁻¹) q)
    (hAt : Z s₀ = f.minPoint) :
    f.curvatureScale δ hδ ^ 2 =
      f.minHeight * deriv (deriv (Similarity.profile δ hδ)) 0 /
        deriv (deriv (liftCircle L f.val.continuousProfile ∘ Z)) s₀ := by
  let h := liftCircle L f.val.continuousProfile
  have hh : ContDiff ℝ 2 h := f.val.contDiff_continuousProfile_lift 2 (by norm_num; linarith)
  have hPos : 0 < h (Z s₀) := by
    rw [hAt]
    exact f.minHeight_pos
  have hCrit : deriv h (Z s₀) = 0 := by
    rw [hAt]
    exact f.singleNeck.min_critical
  have hLabel := labelCurvature_at_critical_of_inverseArea hh hZ hPos hCrit
  have hCurv : 0 < f.axialCurvature := hκ.trans_le f.axialCurvature_ge
  have hRhs : 0 ≤ f.minHeight ^ 5 * deriv (deriv (Similarity.profile δ hδ)) 0 /
      f.axialCurvature :=
    div_nonneg (mul_nonneg (pow_nonneg f.minHeight_pos.le _) (profile_zero_curvature_pos δ hδ).le)
      hCurv.le
  rw [curvatureScale, Real.sq_sqrt hRhs, hLabel, hAt]
  change f.minHeight ^ 5 * deriv (deriv (Similarity.profile δ hδ)) 0 / f.axialCurvature =
    f.minHeight * deriv (deriv (Similarity.profile δ hδ)) 0 /
      (f.axialCurvature / f.minHeight ^ 4)
  rw [div_div_eq_mul_div]
  congr 1
  ring

end InitialNeckClass

/-- Shrinking the jet tolerance to half the reference margin puts a
whole Sobolev ball in a common neck class. -/
theorem exists_initialNeckConditions_ball {L s c η A a l r b B : ℝ} [Fact (0 < L)]
    (hs : 23 / 2 < s) (f : PeriodicSobolev L s)
    (hm : NeckMargins (liftCircle L f.continuousProfile) c η A a l r b B)
    (hLower : ∀ x ∈ Icc l r, η ≤ liftCircle L f.continuousProfile x) :
    ∃ ρ > 0, ∀ g ∈ Metric.ball f ρ,
      InitialNeckConditions (liftCircle L g.continuousProfile) c (η / 2) A a l r b B := by
  have hHalf : η / 2 ≤ η := half_le_self hm.margin_pos.le
  have hmHalf : NeckMargins (liftCircle L f.continuousProfile) c (η / 2) A a l r b B := by
    refine ⟨half_pos hm.margin_pos, hm.left_exterior_order, hm.left_side_order,
      hm.center_order, hm.right_side_order, hm.right_exterior_order, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linarith [hm.left_inside]
    · linarith [hm.right_inside]
    · intro x hx hSide
      linarith [hm.exterior x hx hSide]
    · intro x hx
      linarith [hm.descending x hx]
    · intro x hx
      exact hHalf.trans (hm.ascending x hx)
    · intro x hx
      exact hHalf.trans (hm.convex_center x hx)
  obtain ⟨ρ, hρ, hBall⟩ := exists_sobolev_neck_ball hs f hmHalf
  refine ⟨ρ, hρ, ?_⟩
  intro g hg
  obtain ⟨hclose, hGeometry⟩ := hBall g hg
  let h := liftCircle L f.continuousProfile
  let v := liftCircle L g.continuousProfile
  have hHeight (x : ℝ) : |v x - h x| < η / 2 := by
    simpa only [circleJet, iteratedDeriv_zero, h, v] using hclose 0 (by decide) x
  have hSlope (x : ℝ) : |deriv v x - deriv h x| < η / 2 := by
    simpa only [circleJet, iteratedDeriv_one, h, v] using hclose 1 (by decide) x
  refine ⟨?_, ?_, ?_, ?_, ?_, hGeometry⟩
  · intro x hx
    linarith [(abs_lt.mp (hHeight x)).1, hLower x hx, hm.margin_pos]
  · intro x hx
    linarith [(abs_lt.mp (hSlope x)).2, hm.descending x hx]
  · intro x hx
    linarith [(abs_lt.mp (hSlope x)).1, hm.ascending x hx]
  · intro x hx
    have hCurv : |deriv (deriv v) x - deriv (deriv h) x| < η / 2 := by
      simpa only [jet_two_eq_deriv_deriv, h, v] using hclose 2 (by decide) x
    linarith [(abs_lt.mp hCurv).1, hm.convex_center x hx]
  · intro x hx hSide
    change c + η / 2 ≤ v x
    have hReference : c + η ≤ h x := hm.exterior x hx hSide
    linarith only [(abs_lt.mp (hHeight x)).1, hReference]

namespace Prop01Model

/-- At the fixed crossing level of the exact model, a positive-radius
Sobolev ball uses one common neck class. -/
theorem model_initialNeckConditions_ball_of_crossing {L s m c₀ r : ℝ} [Fact (0 < L)]
    (hm : 0 < m) (δ : ℝ) (hδ : 2 < δ) (hs : 23 / 2 < s) (hr : 0 < r)
    (hrSmall : r < 1 / 16) (hroot : liftCircle 1 (modelRadius m δ hδ) r = c₀) :
    let G := modelRadius m δ hδ
    let b := axialCoordinate (show 0 < L from Fact.out) G (modelRadius_pos hm δ hδ) (1 / 16)
    let f : PeriodicSobolev L s := modelSobolev hm δ hδ s
    ∃ d κ ρ : ℝ, 0 < κ ∧ 0 < ρ ∧ ∀ g ∈ Metric.ball f ρ,
      InitialNeckConditions (liftCircle L g.continuousProfile) c₀ κ
        (-(L / 2)) (-b) (-d) d b (L / 2) := by
  let hL : 0 < L := Fact.out
  let G := modelRadius m δ hδ
  let b := axialCoordinate hL G (modelRadius_pos hm δ hδ) (1 / 16)
  let f : PeriodicSobolev L s := modelSobolev hm δ hδ s
  obtain ⟨d, η, hη, hMargins⟩ := model_neck_margins_of_crossing hL hm δ hδ hr hrSmall hroot
  have hf : f.continuousProfile = modelGraph hL hm δ hδ :=
    continuousProfile_modelSobolev hm δ hδ (by linarith)
  have hmargins : NeckMargins (liftCircle L f.continuousProfile) c₀ η
      (-(L / 2)) (-b) (-d) d b (L / 2) := by
    rw [hf]
    exact hMargins
  have hLower (x : ℝ) (_ : x ∈ Icc (-d) d) : η ≤ liftCircle L f.continuousProfile x := by
    rw [hf, modelGraph, liftCircle_graph, graphLift]
    exact hη.trans ((half_le_self hm.le).trans (le_modelRadius hm.le δ hδ _))
  obtain ⟨ρ, hρ, hBall⟩ := exists_initialNeckConditions_ball hs f hmargins hLower
  exact ⟨d, η / 2, ρ, half_pos hmargins.margin_pos, hρ, hBall⟩

end Prop01Model

end DropFormation.Manuscript.AppF
