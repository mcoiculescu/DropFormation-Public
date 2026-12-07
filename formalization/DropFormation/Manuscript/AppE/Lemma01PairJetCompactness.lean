import DropFormation.Manuscript.AppE.Lemma01PairCompactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Spatial derivatives of the limiting histories

Spatial finite differences transfer a common time modulus to a derivative
under a bound on the next spatial derivative. The transfer is used twice
for the two derivatives needed in the symmetric kernel formula.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairJetCompactness

open Filter Set
open scoped Topology

def TimeEquicontinuousOnBoxes (f : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ ε : ℝ, 0 < ε → ∃ d : ℝ, 0 < d ∧
    ∀ n t s x, |t| ≤ R → |s| ≤ R → |x| ≤ R → |t - s| < d → |f n t x - f n s x| < ε

def BoundedOnBoxes (f : ℕ → ℝ → ℝ → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 ≤ A ∧ ∀ n t x, |t| ≤ R → |x| ≤ R → |f n t x| ≤ A

/-- A uniform clock-derivative bound gives a common modulus after constant endpoint extension. -/
theorem timeEquicontinuousOnBoxes_of_historyDeriv {a : ℕ → ℝ} {f f' : ℕ → ℝ → ℝ → ℝ}
    (ha : ∀ n, a n ≤ 0)
    (hf : ∀ n t x, t ∈ Icc (a n) 0 → HasDerivWithinAt (fun v => f n v x)
      (f' n t x) (Icc (a n) 0) t)
    (hBound : ∀ R : ℝ, 0 < R → ∃ A : ℝ, 0 ≤ A ∧ ∀ n t x,
      t ∈ Icc (a n) 0 → |x| ≤ R → |f' n t x| ≤ A) :
    TimeEquicontinuousOnBoxes (fun n t x => f n (Lemma01PairCompactness.historyTime (a n) t) x) := by
  intro R hR ε hε
  obtain ⟨A, hA, hBound⟩ := hBound R hR
  have hAPlus : 0 < A + 1 := by positivity
  refine ⟨ε / (A + 1), div_pos hε hAPlus, ?_⟩
  intro n t s x _ _ hx hts
  let T := Lemma01PairCompactness.historyTime (a n) t
  let S := Lemma01PairCompactness.historyTime (a n) s
  have hT : T ∈ Icc (a n) 0 := Lemma01PairCompactness.historyTime_mem (ha n)
  have hS : S ∈ Icc (a n) 0 := Lemma01PairCompactness.historyTime_mem (ha n)
  have hMVT := (convex_Icc (a n) 0).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun v hv => hf n v x hv) (fun v hv => by
      simpa only [Real.norm_eq_abs] using hBound n v x hv hx) hS hT
  have hLip : |T - S| ≤ |t - s| := by
    simpa only [T, S, Real.dist_eq, NNReal.coe_one, one_mul] using
      (Lemma01PairCompactness.lipschitzWith_historyTime (a n)).dist_le_mul t s
  change |f n T x - f n S x| < ε
  calc
    _ ≤ A * |T - S| := by simpa only [Real.norm_eq_abs] using hMVT
    _ ≤ A * |t - s| := mul_le_mul_of_nonneg_left hLip hA
    _ ≤ (A + 1) * |t - s| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < ε := (lt_div_iff₀' hAPlus).mp hts

private theorem finiteDifference_error {f g : ℝ → ℝ} {x h A : ℝ} (hh : 0 < h)
    (hd : ∀ y ∈ Icc x (x + h), HasDerivAt f (g y) y)
    (hOsc : ∀ y ∈ Icc x (x + h), |g y - g x| ≤ A * h) :
    |g x - (f (x + h) - f x) / h| ≤ A * h := by
  have hx : x < x + h := by linarith only [hh]
  obtain ⟨y, hy, hEq⟩ := exists_hasDerivAt_eq_slope f g hx
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Ioo_subset_Icc_self hz))
  rw [add_sub_cancel_left] at hEq
  rw [← hEq, abs_sub_comm]
  exact hOsc y (Ioo_subset_Icc_self hy)

theorem TimeEquicontinuousOnBoxes.spatialDerivative {f g g' : ℕ → ℝ → ℝ → ℝ}
    (hf : TimeEquicontinuousOnBoxes f) (hg' : BoundedOnBoxes g')
    (hDeriv : ∀ n t x, HasDerivAt (f n t) (g n t x) x)
    (hDeriv' : ∀ n t x, HasDerivAt (g n t) (g' n t x) x) :
    TimeEquicontinuousOnBoxes g := by
  intro R hR ε hε
  have hR' : 0 < R + 1 := by linarith only [hR]
  obtain ⟨A, hA, hA_bound⟩ := hg' (R + 1) hR'
  let h := min 1 (ε / (8 * (A + 1)))
  have hPos : 0 < h := lt_min zero_lt_one (div_pos hε (by positivity))
  have hOne : h ≤ 1 := min_le_left _ _
  have hSmall : (A + 1) * h ≤ ε / 8 := by
    have hh := (le_div_iff₀ (show 0 < 8 * (A + 1) by positivity)).mp (min_le_right 1 (ε / (8 * (A + 1))))
    change h * (8 * (A + 1)) ≤ ε at hh
    linarith only [hh, show h * (8 * (A + 1)) = 8 * ((A + 1) * h) by ring]
  obtain ⟨d, hd, hTime⟩ := hf (R + 1) hR' (ε * h / 8) (by positivity)
  refine ⟨d, hd, ?_⟩
  intro n t s x ht hs hx hts
  have hAx : |x + h| ≤ R + 1 := (abs_add_le x h).trans
    (by rw [abs_of_pos hPos]; linarith only [hx, hOne])
  have hx' : |x| ≤ R + 1 := by linarith only [hx]
  have hError (τ : ℝ) (hτ : |τ| ≤ R) :
      |g n τ x - (f n τ (x + h) - f n τ x) / h| ≤ A * h := by
    apply finiteDifference_error hPos (fun y _ => hDeriv n τ y)
    intro y hy
    have hxy : x ≤ x + h := by linarith only [hPos]
    have hDist := (convex_Icc x (x + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g n τ) (f' := g' n τ) (fun z _ => (hDeriv' n τ z).hasDerivWithinAt)
      (fun z hz => by
        rw [Real.norm_eq_abs]
        refine hA_bound n τ z (by linarith only [hτ]) (abs_le.mpr ?_)
        exact ⟨((abs_le.mp hx').1).trans hz.1, hz.2.trans (abs_le.mp hAx).2⟩)
      (left_mem_Icc.mpr hxy) hy
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hy.1)] at hDist
    exact hDist.trans (mul_le_mul_of_nonneg_left (by linarith only [hy.2]) hA)
  let Dt := (f n t (x + h) - f n t x) / h
  let Ds := (f n s (x + h) - f n s x) / h
  have hD : |Dt - Ds| < ε / 4 := by
    have hEq : Dt - Ds = ((f n t (x + h) - f n s (x + h)) - (f n t x - f n s x)) / h := by
      dsimp only [Dt, Ds]
      ring
    rw [hEq, abs_div, abs_of_pos hPos]
    apply (div_lt_iff₀ hPos).mpr
    have hτ : |t| ≤ R + 1 := by linarith only [ht]
    have hσ : |s| ≤ R + 1 := by linarith only [hs]
    have hFirst := hTime n t s (x + h) hτ hσ hAx hts
    have hSecond := hTime n t s x hτ hσ hx' hts
    have hSub := abs_sub (f n t (x + h) - f n s (x + h)) (f n t x - f n s x)
    linarith only [hFirst, hSecond, hSub, show ε / 4 * h = 2 * (ε * h / 8) by ring]
  have hE := (abs_sub_le (g n t x) Dt (g n s x)).trans
    (add_le_add le_rfl (abs_sub_le Dt Ds (g n s x)))
  rw [abs_sub_comm Ds (g n s x)] at hE
  have hM : A * h ≤ ε / 8 := by linarith only [hSmall, hPos, show (A + 1) * h = A * h + h by ring]
  have hEt : |g n t x - Dt| ≤ A * h := hError t ht
  have hEs : |g n s x - Ds| ≤ A * h := hError s hs
  linarith only [hE, hEt, hEs, hD, hM, hε]

/-- A common time modulus and a bound on the spatial derivative give a joint modulus. -/
theorem spacetimeEquicontinuity {f f' : ℕ → ℝ → ℝ → ℝ}
    (hf : TimeEquicontinuousOnBoxes f) (hf' : BoundedOnBoxes f')
    (hDeriv : ∀ n t x, HasDerivAt (f n t) (f' n t x) x)
    (K : Set (ℝ × ℝ)) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ n p, p ∈ K → ∀ q ∈ K, dist p q < d →
      dist (f n p.1 p.2) (f n q.1 q.2) < ε := by
  let size (p : ℝ × ℝ) := max |p.1| |p.2|
  have hSizeCont : Continuous size := (continuous_abs.comp continuous_fst).max
    (continuous_abs.comp continuous_snd)
  obtain ⟨R₀, hR₀⟩ := (hK.image hSizeCont).bddAbove
  let R := max R₀ 1
  have hR : 0 < R := zero_lt_one.trans_le (le_max_right _ _)
  have hR_bound (p : ℝ × ℝ) (hp : p ∈ K) : |p.1| ≤ R ∧ |p.2| ≤ R := by
    have h := (hR₀ (mem_image_of_mem size hp)).trans (le_max_left R₀ 1)
    exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  obtain ⟨A, hA, hA_bound⟩ := hf' R hR
  obtain ⟨d₀, hd₀, htime⟩ := hf R hR (ε / 2) (half_pos hε)
  let d₁ := (ε / 2) / (A + 1)
  have hd₁ : 0 < d₁ := div_pos (half_pos hε) (by positivity)
  refine ⟨min d₀ d₁, lt_min hd₀ hd₁, ?_⟩
  intro n p hp q hq hpq
  have hP := hR_bound p hp
  have hQ := hR_bound q hq
  have hT : |p.1 - q.1| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_left _ _
  have hX : |p.2 - q.2| ≤ dist p q := by
    rw [← Real.dist_eq, Prod.dist_eq]
    exact le_max_right _ _
  have h₁ := htime n p.1 q.1 p.2 hP.1 hQ.1 hP.2
    ((hT.trans_lt hpq).trans_le (min_le_left _ _))
  have hL := (convex_uIcc (𝕜 := ℝ) p.2 q.2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := f n q.1) (f' := f' n q.1)
    (fun z _ => (hDeriv n q.1 z).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs]
      exact hA_bound n q.1 z hQ.1 (abs_le.mpr
        ⟨(le_min (abs_le.mp hP.2).1 (abs_le.mp hQ.2).1).trans hz.1,
         hz.2.trans (max_le (abs_le.mp hP.2).2 (abs_le.mp hQ.2).2)⟩))
    right_mem_uIcc left_mem_uIcc
  simp only [Real.norm_eq_abs] at hL
  have h₂ : |f n q.1 p.2 - f n q.1 q.2| < ε / 2 := by
    calc
      _ ≤ A * |p.2 - q.2| := hL
      _ ≤ (A + 1) * |p.2 - q.2| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (A + 1) * d₁ := mul_lt_mul_of_pos_left
        ((hX.trans_lt hpq).trans_le (min_le_right _ _)) (by positivity)
      _ = _ := by dsimp only [d₁]; rw [mul_comm, div_mul_cancel₀ _ (by positivity)]
  rw [Real.dist_eq]
  exact (abs_sub_le (f n p.1 p.2) (f n q.1 p.2) (f n q.1 q.2)).trans_lt
    (by linarith only [h₁, h₂])

/-- Locally uniform convergence of the values and next jet identifies the spatial derivative. -/
theorem hasDerivAt_spatialLimit {f g : ℕ → ℝ × ℝ → ℝ} {F G : ℝ × ℝ → ℝ}
    (hf : TendstoLocallyUniformly f F atTop) (hg : TendstoLocallyUniformly g G atTop)
    (hDeriv : ∀ n t x, HasDerivAt (fun y => f n (t, y)) (g n (t, x)) x) (t x : ℝ) :
    HasDerivAt (fun y => F (t, y)) (G (t, x)) x := by
  have hMap : Continuous (fun y : ℝ => (t, y)) := continuous_const.prodMk continuous_id
  have hSlice := (hg.comp _ hMap).tendstoLocallyUniformlyOn (s := univ)
  apply hasDerivAt_of_tendstoLocallyUniformlyOn isOpen_univ hSlice
    (Eventually.of_forall (fun n y _ => hDeriv n t y)) ?_ (mem_univ x)
  intro y _
  exact ((hf.comp _ hMap).tendstoLocallyUniformlyOn (s := univ)).tendsto_at (mem_univ y)

/-- A common subsequence converges locally uniformly through two spatial derivatives. -/
theorem exists_spatialJetLimits {f f₁ f₂ f₃ : ℕ → ℝ → ℝ → ℝ}
    (hCont : ∀ n, Continuous (fun p : ℝ × ℝ => (f n p.1 p.2, f₁ n p.1 p.2, f₂ n p.1 p.2)))
    (hTime : TimeEquicontinuousOnBoxes f)
    (h₀Bound : BoundedOnBoxes f) (h₁Bound : BoundedOnBoxes f₁)
    (h₂Bound : BoundedOnBoxes f₂) (h₃Bound : BoundedOnBoxes f₃)
    (h₀Deriv : ∀ n t x, HasDerivAt (f n t) (f₁ n t x) x)
    (h₁Deriv : ∀ n t x, HasDerivAt (f₁ n t) (f₂ n t x) x)
    (h₂Deriv : ∀ n t x, HasDerivAt (f₂ n t) (f₃ n t x) x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ F F₁ F₂ : ℝ × ℝ → ℝ,
      TendstoLocallyUniformly (fun n p => f (φ n) p.1 p.2) F atTop ∧
      TendstoLocallyUniformly (fun n p => f₁ (φ n) p.1 p.2) F₁ atTop ∧
      TendstoLocallyUniformly (fun n p => f₂ (φ n) p.1 p.2) F₂ atTop ∧
      (∀ t x, HasDerivAt (fun y => F (t, y)) (F₁ (t, x)) x) ∧
      ∀ t x, HasDerivAt (fun y => F₁ (t, y)) (F₂ (t, x)) x := by
  have hTime₁ := hTime.spatialDerivative h₂Bound h₀Deriv h₁Deriv
  have hTime₂ := hTime₁.spatialDerivative h₃Bound h₁Deriv h₂Deriv
  let pack (n : ℕ) (p : ℝ × ℝ) := (f n p.1 p.2, f₁ n p.1 p.2, f₂ n p.1 p.2)
  have hEq : ∀ K : Set (ℝ × ℝ), IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∃ d : ℝ, 0 < d ∧ ∀ n p, p ∈ K → ∀ q ∈ K, dist p q < d → dist (pack n p) (pack n q) < ε := by
    intro K hK ε hε
    obtain ⟨d₀, hd₀, h₀⟩ := spacetimeEquicontinuity hTime h₁Bound h₀Deriv K hK ε hε
    obtain ⟨d₁, hd₁, h₁⟩ := spacetimeEquicontinuity hTime₁ h₂Bound h₁Deriv K hK ε hε
    obtain ⟨d₂, hd₂, h₂⟩ := spacetimeEquicontinuity hTime₂ h₃Bound h₂Deriv K hK ε hε
    refine ⟨min d₀ (min d₁ d₂), lt_min hd₀ (lt_min hd₁ hd₂), ?_⟩
    intro n p hp q hq hNear
    simp only [pack, Prod.dist_eq, max_lt_iff]
    exact ⟨h₀ n p hp q hq (hNear.trans_le (min_le_left _ _)),
      h₁ n p hp q hq (hNear.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
      h₂ n p hp q hq (hNear.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
  have hValue (p : ℝ × ℝ) : ∃ B : ℝ, ∀ n, dist (pack n p) (0 : ℝ × (ℝ × ℝ)) ≤ B := by
    let R := max |p.1| |p.2| + 1
    have hp₁ : |p.1| ≤ R := (le_max_left _ _).trans (by dsimp only [R]; linarith)
    have hp₂ : |p.2| ≤ R := (le_max_right _ _).trans (by dsimp only [R]; linarith)
    have hR : 0 < R := by dsimp only [R]; positivity
    obtain ⟨B₀, _, h₀⟩ := h₀Bound R hR
    obtain ⟨B₁, _, h₁⟩ := h₁Bound R hR
    obtain ⟨B₂, _, h₂⟩ := h₂Bound R hR
    refine ⟨max B₀ (max B₁ B₂), fun n => ?_⟩
    simp only [pack, Prod.dist_eq, Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero, max_le_iff]
    exact ⟨(h₀ n p.1 p.2 hp₁ hp₂).trans (le_max_left _ _),
      (h₁ n p.1 p.2 hp₁ hp₂).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (h₂ n p.1 p.2 hp₁ hp₂).trans ((le_max_right _ _).trans (le_max_right _ _))⟩
  obtain ⟨φ, hφ, G, hG⟩ := Lemma01PairCompactness.exists_locallyUniformLimit
    (f := pack) 0 hCont hEq hValue
  have h₀ := uniformContinuous_fst.comp_tendstoLocallyUniformly hG
  have h₁ := (uniformContinuous_fst.comp uniformContinuous_snd).comp_tendstoLocallyUniformly hG
  have h₂ := (uniformContinuous_snd.comp uniformContinuous_snd).comp_tendstoLocallyUniformly hG
  exact ⟨φ, hφ, _, _, _, h₀, h₁, h₂,
    hasDerivAt_spatialLimit h₀ h₁ (fun n => h₀Deriv (φ n)),
    hasDerivAt_spatialLimit h₁ h₂ (fun n => h₁Deriv (φ n))⟩

end DropFormation.Manuscript.AppE.Lemma01PairJetCompactness
