import DropFormation.Manuscript.S06.Prop01Local
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum

/-!
# The local normalized closure in Proposition 6.1

Uniform jet and increment bounds propagate through the exact closure polynomial.
The third residual derivative controls the Hölder increment of the second.
-/

namespace DropFormation.Manuscript.S06.Prop01ClosureJets

open Set Finset
open scoped BigOperators ContDiff Topology

/-- Uniform pointwise and Hölder bounds for each derivative through order `k`. -/
structure JetBounds (K : Set ℝ) (k : ℕ) (α C : ℝ) (f : ℝ → ℝ) : Prop where
  nonneg : 0 ≤ C
  smooth : ∀ x ∈ K, ContDiffAt ℝ k f x
  pointwise : ∀ j ≤ k, ∀ x ∈ K, |iteratedDeriv j f x| ≤ C
  increment : ∀ j ≤ k, ∀ x ∈ K, ∀ y ∈ K,
    |iteratedDeriv j f y - iteratedDeriv j f x| ≤ C * |y - x| ^ α

namespace JetBounds

variable {K : Set ℝ} {k j : ℕ} {α A B D : ℝ} {f g : ℝ → ℝ}

theorem mono (hf : JetBounds K k α A f) (h : A ≤ B) : JetBounds K k α B f :=
  ⟨hf.nonneg.trans h, hf.smooth, fun j hj x hx => (hf.pointwise j hj x hx).trans h,
    fun j hj x hx y hy => (hf.increment j hj x hx y hy).trans
      (mul_le_mul_of_nonneg_right h (Real.rpow_nonneg (abs_nonneg _) _))⟩

theorem const (c : ℝ) : JetBounds K k α |c| (fun _ => c) := by
  refine ⟨abs_nonneg _, fun _ _ => contDiffAt_const, ?_, ?_⟩
  · intro j _ x _
    rw [iteratedDeriv_const]
    split <;> simp only [abs_zero, abs_nonneg, le_rfl]
  · intro j _ x _ y _
    simp only [iteratedDeriv_const, sub_self, abs_zero]
    positivity

theorem add (hf : JetBounds K k α A f) (hg : JetBounds K k α B g) :
    JetBounds K k α (A + B) (fun x => f x + g x) := by
  have hd (j : ℕ) (hj : j ≤ k) (x : ℝ) (hx : x ∈ K) :
      iteratedDeriv j (fun z => f z + g z) x = iteratedDeriv j f x + iteratedDeriv j g x :=
    iteratedDeriv_fun_add ((hf.smooth x hx).of_le (by exact_mod_cast hj))
      ((hg.smooth x hx).of_le (by exact_mod_cast hj))
  refine ⟨add_nonneg hf.nonneg hg.nonneg, fun x hx => (hf.smooth x hx).add (hg.smooth x hx), ?_, ?_⟩
  · intro j hj x hx
    rw [hd j hj x hx]
    exact (abs_add_le _ _).trans (add_le_add (hf.pointwise j hj x hx) (hg.pointwise j hj x hx))
  · intro j hj x hx y hy
    rw [hd j hj x hx, hd j hj y hy, add_sub_add_comm, add_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (hf.increment j hj x hx y hy) (hg.increment j hj x hx y hy))

theorem scale (hf : JetBounds K k α A f) (c : ℝ) :
    JetBounds K k α (|c| * A) (fun x => c * f x) := by
  refine ⟨mul_nonneg (abs_nonneg _) hf.nonneg, fun x hx => contDiffAt_const.mul (hf.smooth x hx), ?_, ?_⟩
  · intro j hj x hx
    rw [iteratedDeriv_const_mul_field, abs_mul]
    exact mul_le_mul_of_nonneg_left (hf.pointwise j hj x hx) (abs_nonneg _)
  · intro j hj x hx y hy
    simp only [iteratedDeriv_const_mul_field]
    rw [← mul_sub, abs_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hf.increment j hj x hx y hy) (abs_nonneg _)

theorem sub (hf : JetBounds K k α A f) (hg : JetBounds K k α B g) :
    JetBounds K k α (A + B) (fun x => f x - g x) := by
  simpa only [abs_neg, abs_one, one_mul, neg_one_mul, sub_eq_add_neg] using hf.add (hg.scale (-1))

private theorem abs_weighted_choose_sum_le {F : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hj : j ≤ k) (h : ∀ i ∈ range (j + 1), |F i| ≤ c) :
    |∑ i ∈ range (j + 1), (j.choose i : ℝ) * F i| ≤ (2 : ℝ) ^ k * c := by
  have hSum : (∑ i ∈ range (j + 1), (j.choose i : ℝ)) = 2 ^ j := by
    exact_mod_cast Nat.sum_range_choose j
  calc
    _ ≤ ∑ i ∈ range (j + 1), |(j.choose i : ℝ) * F i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range (j + 1), (j.choose i : ℝ) * c := by
      apply sum_le_sum
      intro i hi
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (h i hi) (Nat.cast_nonneg _)
    _ = (2 : ℝ) ^ j * c := by rw [← sum_mul, hSum]
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hj) hc

theorem mul (hf : JetBounds K k α A f) (hg : JetBounds K k α B g) :
    JetBounds K k α ((2 : ℝ) ^ (k + 1) * A * B) (fun x => f x * g x) := by
  have hA := hf.nonneg
  have hB := hg.nonneg
  have hd (j : ℕ) (hj : j ≤ k) (x : ℝ) (hx : x ∈ K) :
      iteratedDeriv j (fun z => f z * g z) x =
        ∑ i ∈ range (j + 1), (j.choose i : ℝ) * (iteratedDeriv i f x * iteratedDeriv (j - i) g x) := by
    simpa only [mul_assoc] using (iteratedDeriv_fun_mul
      ((hf.smooth x hx).of_le (by exact_mod_cast hj)) ((hg.smooth x hx).of_le (by exact_mod_cast hj)))
  refine ⟨by positivity, fun x hx => (hf.smooth x hx).mul (hg.smooth x hx), ?_, ?_⟩
  · intro j hj x hx
    rw [hd j hj x hx]
    have h := abs_weighted_choose_sum_le (c := A * B) (by positivity) hj (F := fun i =>
      iteratedDeriv i f x * iteratedDeriv (j - i) g x) (fun i hi => by
        rw [abs_mul]
        exact mul_le_mul (hf.pointwise i (by have := mem_range.mp hi; omega) x hx)
          (hg.pointwise (j - i) ((Nat.sub_le _ _).trans hj) x hx) (abs_nonneg _) hA)
    calc
      _ ≤ (2 : ℝ) ^ k * (A * B) := h
      _ ≤ (2 : ℝ) ^ k * (2 * A * B) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hA hB]) (by positivity)
      _ = _ := by rw [pow_succ]; ring
  · intro j hj x hx y hy
    let d := |y - x| ^ α
    have hd₀ : 0 ≤ d := Real.rpow_nonneg (abs_nonneg _) _
    rw [hd j hj x hx, hd j hj y hy, ← sum_sub_distrib]
    simp only [← mul_sub]
    have h := abs_weighted_choose_sum_le (c := 2 * A * B * d) (by positivity) hj
      (F := fun i => iteratedDeriv i f y * iteratedDeriv (j - i) g y -
        iteratedDeriv i f x * iteratedDeriv (j - i) g x) (fun i hi => by
        let u := iteratedDeriv i f
        let v := iteratedDeriv (j - i) g
        have hi' : i ≤ k := by have := mem_range.mp hi; omega
        have hji : j - i ≤ k := (Nat.sub_le _ _).trans hj
        change |u y * v y - u x * v x| ≤ _
        rw [show u y * v y - u x * v x = (u y - u x) * v y + u x * (v y - v x) by ring]
        calc
          _ ≤ |(u y - u x) * v y| + |u x * (v y - v x)| := abs_add_le _ _
          _ ≤ (A * d) * B + A * (B * d) := by
            simp only [abs_mul]
            exact add_le_add
              (mul_le_mul (hf.increment i hi' x hx y hy) (hg.pointwise (j - i) hji y hy)
                (abs_nonneg _) (by positivity))
              (mul_le_mul (hf.pointwise i hi' x hx) (hg.increment (j - i) hji x hx y hy)
                (abs_nonneg _) hA)
          _ = _ := by ring)
    refine h.trans_eq ?_
    rw [pow_succ]
    ring

theorem pow (hf : JetBounds K k α A f) (n : ℕ) :
    JetBounds K k α (((2 : ℝ) ^ (k + 1) * A) ^ n) (fun x => f x ^ n) := by
  induction n with
  | zero => simpa only [pow_zero, abs_one] using (const (K := K) (k := k) (α := α) (1 : ℝ))
  | succ n ih =>
    have h := ih.mul hf
    have he : (2 : ℝ) ^ (k + 1) * ((2 : ℝ) ^ (k + 1) * A) ^ n * A =
        (((2 : ℝ) ^ (k + 1) * A) ^ (n + 1)) := by rw [pow_succ]; ring
    rw [he] at h
    simpa only [pow_succ] using h

theorem of_le (hf : JetBounds K k α A f) (hjk : j ≤ k) : JetBounds K j α A f := by
  refine ⟨hf.nonneg, fun x hx => (hf.smooth x hx).of_le (by exact_mod_cast hjk), ?_, ?_⟩
  · exact fun n hn => hf.pointwise n (hn.trans hjk)
  · exact fun n hn => hf.increment n (hn.trans hjk)

end JetBounds

private theorem contDiffAt_iteratedDeriv {j k n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (h : k + j ≤ n) : ContDiffAt ℝ k (iteratedDeriv j f) x := by
  let e := ((ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).symm).toContinuousLinearEquiv
  rw [iteratedDeriv_eq_equiv_comp]
  change ContDiffAt ℝ k (e ∘ iteratedFDeriv ℝ j f) x
  have hCast : (k : ℕ∞ω) + (j : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast h
  exact e.toContinuousLinearMap.contDiff.contDiffAt.comp x
    (hf.iteratedFDeriv_right hCast)

private theorem iteratedDeriv_add_order (j k : ℕ) (f : ℝ → ℝ) :
    iteratedDeriv k (iteratedDeriv j f) = iteratedDeriv (k + j) f := by
  simp only [iteratedDeriv_eq_iterate, Function.iterate_add, Function.comp_apply]

/-- The same constant bounds the derivatives of a fixed jet in the remaining orders. -/
theorem JetBounds.shift {K : Set ℝ} {α C : ℝ} {f : ℝ → ℝ} {j k : ℕ}
    (hf : JetBounds K (k + j) α C f) : JetBounds K k α C (iteratedDeriv j f) := by
  refine ⟨hf.nonneg, fun x hx => contDiffAt_iteratedDeriv (hf.smooth x hx) le_rfl, ?_, ?_⟩
  · intro i hi x hx
    rw [iteratedDeriv_add_order]
    exact hf.pointwise _ (Nat.add_le_add_right hi j) x hx
  · intro i hi x hx y hy
    rw [iteratedDeriv_add_order]
    exact hf.increment _ (Nat.add_le_add_right hi j) x hx y hy

/-- Derivative of an iterated jet at every point with one further local derivative. -/
theorem hasDerivAt_jet {j n : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hf : ContDiffAt ℝ n f x) (hj : j + 1 ≤ n) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  have h : ContDiffAt ℝ 1 (iteratedDeriv j f) x :=
    contDiffAt_iteratedDeriv hf (by omega)
  rw [iteratedDeriv_succ]
  exact (h.differentiableAt (by norm_num)).hasDerivAt

private theorem abs_le_twice_rpow {d α : ℝ} (hd : 0 ≤ d) (hd₂ : d ≤ 2)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) : d ≤ 2 * d ^ α := by
  have hExp : α + (1 - α) = 1 := by ring
  calc
    d = d ^ α * d ^ (1 - α) := by
      rw [← Real.rpow_add_of_nonneg hd hα (sub_nonneg.mpr hα₁), hExp, Real.rpow_one]
    _ ≤ d ^ α * (2 : ℝ) ^ (1 - α) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hd hd₂ (sub_nonneg.mpr hα₁)) (Real.rpow_nonneg hd _)
    _ ≤ d ^ α * (2 : ℝ) ^ (1 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (Real.rpow_nonneg hd _)
    _ = _ := by rw [Real.rpow_one, mul_comm]

/-- On a convex interval of diameter at most two, the lower jet increments
follow from the bounds for the next derivatives. -/
theorem jetBounds_of_top_increment {K : Set ℝ} {k : ℕ} {α C : ℝ} {f : ℝ → ℝ}
    (hK : Convex ℝ K) (hBox : K ⊆ Icc (-1 : ℝ) 1) (hC : 0 ≤ C)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hSmooth : ∀ x ∈ K, ContDiffAt ℝ k f x)
    (hPoint : ∀ j ≤ k, ∀ x ∈ K, |iteratedDeriv j f x| ≤ C)
    (hTop : ∀ x ∈ K, ∀ y ∈ K, |iteratedDeriv k f y - iteratedDeriv k f x| ≤ C * |y - x| ^ α) :
    JetBounds K k α (2 * C) f := by
  have hUpper : C ≤ 2 * C := by linarith
  refine ⟨by positivity, hSmooth, fun j hj x hx => (hPoint j hj x hx).trans hUpper, ?_⟩
  intro j hj x hx y hy
  by_cases he : j = k
  · subst j
    exact (hTop x hx y hy).trans (mul_le_mul_of_nonneg_right hUpper
      (Real.rpow_nonneg (abs_nonneg _) _))
  have hj' : j + 1 ≤ k := by omega
  have hDeriv (z : ℝ) (hz : z ∈ K) :
      HasDerivWithinAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f z) K z :=
    (hasDerivAt_jet (hSmooth z hz) hj').hasDerivWithinAt
  have hDiff := hK.norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv
    (fun z hz => by simpa only [Real.norm_eq_abs] using hPoint _ hj' z hz) hx hy
  have hDist : |y - x| ≤ 2 := by
    have hx' := hBox hx
    have hy' := hBox hy
    exact abs_le.mpr ⟨by linarith [hy'.1, hx'.2], by linarith [hy'.2, hx'.1]⟩
  calc
    _ ≤ C * |y - x| := by simpa only [Real.norm_eq_abs] using hDiff
    _ ≤ C * (2 * |y - x| ^ α) := mul_le_mul_of_nonneg_left
      (abs_le_twice_rpow (abs_nonneg _) hDist hα hα₁) hC
    _ = _ := by ring

/-- The exact polynomial factor in the normalized second-order Stokes closure. -/
noncomputable def closurePolynomial (X : ℝ → ℝ) (q : ℝ) (x : ℝ) : ℝ :=
  (1 / 4) * ((3 * X x + q) * X x ^ 5 * iteratedDeriv 2 X x +
    (7 * X x - q) * X x ^ 4 * iteratedDeriv 1 X x ^ 2)

/-- The full normalized closure, including the residual `r = R / H`. -/
noncomputable def normalizedClosure (X r : ℝ → ℝ) (ε q : ℝ) (x : ℝ) : ℝ :=
  ε ^ 2 * closurePolynomial X q x + X x * r x

/-- The normalized closure polynomial and residual are exactly the physical
closure divided by the minimum height. -/
theorem normalizedClosure_eq_physical {m l T : ℝ} (hm : m ≠ 0) (hl : l ≠ 0)
    (X r : ℝ → ℝ) (x : ℝ) :
    normalizedClosure X r (m ^ 3 / l) (T / m) x =
      (Prop01Local.secondOrderClosure (m * X x) (m / l * iteratedDeriv 1 X x)
        (m / l ^ 2 * iteratedDeriv 2 X x) T + (m * X x) * r x) / m := by
  rw [add_div, Prop01Local.secondOrderClosure_normalized hm hl]
  have hR : m * X x * r x / m = X x * r x := by field_simp [hm]
  rw [hR]
  unfold normalizedClosure closurePolynomial
  ring

/-- The residual's third slope is used only between the comparison points.
Continuity of the second jet transfers the estimate to the two endpoints. -/
theorem residual_second_derivative_increment_of_thirdSlope {K : Set ℝ}
    {r r₃ : ℝ → ℝ} {B ε α : ℝ} (hK : Convex ℝ K) (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hα : 0 < α) (hα₁ : α < 1) (hr₂ : ∀ x ∈ K, ContDiffAt ℝ 2 r x)
    (hrD : ∀ x ∈ K, HasDerivWithinAt (iteratedDeriv 2 r) (r₃ x) K x)
    (hRpt : ∀ j ≤ (2 : ℕ), ∀ x ∈ K,
      |iteratedDeriv j r x| ≤ B * min 1 ε ^ min 4 (4 + α - (j : ℝ)))
    (hR₃pt : ∀ x ∈ K, |r₃ x| ≤ B * min 1 ε ^ min 4 (4 + α - 3))
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    |iteratedDeriv 2 r y - iteratedDeriv 2 r x| ≤ 2 * B * ε ^ 2 * |y - x| ^ α := by
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, abs_zero]
    positivity
  let J := Ioo (min x y) (max x y)
  have hmin : min x y ∈ K := by
    rcases le_total x y with h | h
    · simpa only [min_eq_left h] using hx
    · simpa only [min_eq_right h] using hy
  have hmax : max x y ∈ K := by
    rcases le_total x y with h | h
    · simpa only [max_eq_right h] using hy
    · simpa only [max_eq_left h] using hx
  have hlt : min x y < max x y := by
    rcases lt_or_gt_of_ne hxy with h | h
    · simpa only [min_eq_left h.le, max_eq_right h.le] using h
    · simpa only [min_eq_right h.le, max_eq_left h.le] using h
  have hJK : J ⊆ K := Ioo_subset_Icc_self.trans (hK.ordConnected.out hmin hmax)
  have hDeriv (z : ℝ) (hz : z ∈ J) : HasDerivAt (iteratedDeriv 2 r) (r₃ z) z :=
    ((hrD z (hJK hz)).mono hJK).hasDerivAt (isOpen_Ioo.mem_nhds hz)
  have hCoeff (z : ℝ) (hz : z ∈ J) : iteratedDeriv 3 r z = r₃ z := by
    rw [iteratedDeriv_succ]
    exact (hDeriv z hz).deriv
  have hRall (j : ℕ) (hj : j ≤ 3) (z : ℝ) (hz : z ∈ J) :
      |iteratedDeriv j r z| ≤ B * min 1 ε ^ min 4 (4 + α - (j : ℝ)) := by
    by_cases hj₂ : j ≤ 2
    · exact hRpt j hj₂ z (hJK hz)
    · have hj₃ : j = 3 := by omega
      subst j
      rw [hCoeff z hz]
      simpa only [Nat.cast_ofNat] using hR₃pt z (hJK hz)
  have hDerivWithin (z : ℝ) (hz : z ∈ J) :
      HasDerivWithinAt (iteratedDeriv 2 r) (iteratedDeriv 3 r z) J z := by
    rw [hCoeff z hz]
    exact (hDeriv z hz).hasDerivWithinAt
  have hc : (x, y) ∈ closure (J ×ˢ J) := by
    rw [closure_prod_eq, show closure J = Icc (min x y) (max x y) from closure_Ioo hlt.ne]
    exact ⟨⟨min_le_left _ _, le_max_left _ _⟩, ⟨min_le_right _ _, le_max_right _ _⟩⟩
  have hNe : Filter.NeBot (𝓝[J ×ˢ J] (x, y)) := mem_closure_iff_nhdsWithin_neBot.mp hc
  have hxCont : ContinuousAt (iteratedDeriv 2 r) x :=
    (contDiffAt_iteratedDeriv (k := 0) (hr₂ x hx) (by decide)).continuousAt
  have hyCont : ContinuousAt (iteratedDeriv 2 r) y :=
    (contDiffAt_iteratedDeriv (k := 0) (hr₂ y hy) (by decide)).continuousAt
  have hxProd : ContinuousAt (fun z : ℝ × ℝ => iteratedDeriv 2 r z.1) (x, y) :=
    hxCont.comp' continuous_fst.continuousAt
  have hyProd : ContinuousAt (fun z : ℝ × ℝ => iteratedDeriv 2 r z.2) (x, y) :=
    hyCont.comp' continuous_snd.continuousAt
  have hL : ContinuousAt (fun z : ℝ × ℝ => |iteratedDeriv 2 r z.2 - iteratedDeriv 2 r z.1|) (x, y) :=
    (hyProd.sub hxProd).abs
  have hPow : Continuous (fun z : ℝ × ℝ => |z.2 - z.1| ^ α) :=
    (Real.continuous_rpow_const hα.le).comp ((continuous_snd.sub continuous_fst).abs)
  have hR : ContinuousAt (fun z : ℝ × ℝ => 2 * B * ε ^ 2 * |z.2 - z.1| ^ α) (x, y) :=
    (continuous_const.mul hPow).continuousAt
  apply le_of_tendsto_of_tendsto (hb := hNe) hL.continuousWithinAt hR.continuousWithinAt
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact Prop01Local.residual_second_derivative_increment_of_slenderness
    (convex_Ioo _ _) hB hε hα hα₁ hDerivWithin hRall hz.1 hz.2

/-- The local closure is bounded in `C^{2,α}` by a constant times the
squared neck parameter. The third residual derivative is used in the mean value bound. -/
theorem exists_normalized_closure_jets_bound_of_thirdSlope {B α : ℝ}
    (hB : 0 ≤ B) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {K : Set ℝ} {X r r₃ : ℝ → ℝ} {ε q : ℝ},
        Convex ℝ K → K ⊆ Icc (-1 : ℝ) 1 → 0 ≤ ε → q ∈ Icc (1 : ℝ) 2 →
        (∀ x ∈ K, ContDiffAt ℝ 4 X x) → (∀ x ∈ K, ContDiffAt ℝ 2 r x) →
        (∀ x ∈ K, HasDerivWithinAt (iteratedDeriv 2 r) (r₃ x) K x) →
        (∀ j ≤ (4 : ℕ), ∀ x ∈ K, |iteratedDeriv j X x| ≤ B) →
        (∀ x ∈ K, ∀ y ∈ K, |iteratedDeriv 4 X y - iteratedDeriv 4 X x| ≤ B * |y - x| ^ α) →
        (∀ j ≤ (2 : ℕ), ∀ x ∈ K,
          |iteratedDeriv j r x| ≤ B * min 1 ε ^ min 4 (4 + α - (j : ℝ))) →
        (∀ x ∈ K, |r₃ x| ≤ B * min 1 ε ^ min 4 (4 + α - 3)) →
        JetBounds K 2 α (C * ε ^ 2) (normalizedClosure X r ε q) := by
  let D := 2 * B
  let L := (2 : ℝ) ^ (2 + 1 : ℕ)
  let P := |(1 / 4 : ℝ)| *
    (L * (L * (|3| * D + 2) * (L * D) ^ 5) * D + L * (L * (|7| * D + 2) * (L * D) ^ 4) * (L * D) ^ 2)
  let C := P + L * D * (4 * B)
  refine ⟨C, by dsimp [C, P, L, D]; positivity, ?_⟩
  intro K X r r₃ ε q hK hBox hε hq hX hr₂ hrD hXpt hXinc hRpt hR₃pt
  have hXjets : JetBounds K 4 α D X :=
    jetBounds_of_top_increment hK hBox hB hα.le hα₁.le hX hXpt hXinc
  have hx₀ : JetBounds K 2 α D X := hXjets.of_le (by decide)
  have hx₁ : JetBounds K 2 α D (iteratedDeriv 1 X) := (hXjets.of_le (by decide)).shift
  have hx₂ : JetBounds K 2 α D (iteratedDeriv 2 X) := hXjets.shift
  have hQ : JetBounds K 2 α 2 (fun _ => q) :=
    (JetBounds.const q).mono (by rw [abs_of_nonneg (zero_le_one.trans hq.1)]; exact hq.2)
  have hFirst := (((hx₀.scale 3).add hQ).mul (hx₀.pow 5)).mul hx₂
  have hSecond := (((hx₀.scale 7).sub hQ).mul (hx₀.pow 4)).mul (hx₁.pow 2)
  have hP : JetBounds K 2 α P (closurePolynomial X q) := ((hFirst.add hSecond).scale (1 / 4))
  have hrJets : JetBounds K 2 α (2 * (2 * B * ε ^ 2)) r := by
    apply jetBounds_of_top_increment hK hBox (by positivity) hα.le hα₁.le hr₂
    · intro j hj x hx
      refine (Prop01Local.residual_lower_derivative_le hB hε hα.le hj (hRpt j hj x hx)).trans ?_
      nlinarith [mul_nonneg hB (sq_nonneg ε)]
    · exact fun x hx y hy =>
        residual_second_derivative_increment_of_thirdSlope hK hB hε hα hα₁ hr₂ hrD hRpt hR₃pt hx hy
  have hFinal := (hP.scale (ε ^ 2)).add (hx₀.mul hrJets)
  have hScale : |ε ^ 2| * P + (2 : ℝ) ^ (2 + 1 : ℕ) * D * (2 * (2 * B * ε ^ 2)) = C * ε ^ 2 := by
    rw [abs_of_nonneg (sq_nonneg ε)]
    dsimp only [C, L]
    ring
  rw [hScale] at hFinal
  exact hFinal

/-- The same bound with the ambient iterated third derivative as the slope. -/
theorem exists_normalized_closure_jets_bound_of_thirdDeriv {B α : ℝ}
    (hB : 0 ≤ B) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {K : Set ℝ} {X r : ℝ → ℝ} {ε q : ℝ},
        Convex ℝ K → K ⊆ Icc (-1 : ℝ) 1 → 0 ≤ ε → q ∈ Icc (1 : ℝ) 2 →
        (∀ x ∈ K, ContDiffAt ℝ 4 X x) → (∀ x ∈ K, ContDiffAt ℝ 2 r x) →
        (∀ x ∈ K, HasDerivWithinAt (iteratedDeriv 2 r) (iteratedDeriv 3 r x) K x) →
        (∀ j ≤ (4 : ℕ), ∀ x ∈ K, |iteratedDeriv j X x| ≤ B) →
        (∀ x ∈ K, ∀ y ∈ K, |iteratedDeriv 4 X y - iteratedDeriv 4 X x| ≤ B * |y - x| ^ α) →
        (∀ j ≤ (3 : ℕ), ∀ x ∈ K,
          |iteratedDeriv j r x| ≤ B * min 1 ε ^ min 4 (4 + α - (j : ℝ))) →
        JetBounds K 2 α (C * ε ^ 2) (normalizedClosure X r ε q) := by
  obtain ⟨C, hC, hBound⟩ := exists_normalized_closure_jets_bound_of_thirdSlope hB hα hα₁
  refine ⟨C, hC, ?_⟩
  intro K X r ε q hK hBox hε hq hX hr₂ hrD hXpt hXinc hRpt
  refine hBound hK hBox hε hq hX hr₂ hrD hXpt hXinc
    (fun j hj => hRpt j (hj.trans (by decide : (2 : ℕ) ≤ 3))) ?_
  intro x hx
  simpa only [Nat.cast_ofNat] using hRpt 3 le_rfl x hx

/-- The same bound when the residual is given as locally `C³`. -/
theorem exists_normalized_closure_jets_bound {B α : ℝ} (hB : 0 ≤ B) (hα : 0 < α) (hα₁ : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {K : Set ℝ} {X r : ℝ → ℝ} {ε q : ℝ},
        Convex ℝ K → K ⊆ Icc (-1 : ℝ) 1 → 0 ≤ ε → q ∈ Icc (1 : ℝ) 2 →
        (∀ x ∈ K, ContDiffAt ℝ 4 X x) → (∀ x ∈ K, ContDiffAt ℝ 3 r x) →
        (∀ j ≤ (4 : ℕ), ∀ x ∈ K, |iteratedDeriv j X x| ≤ B) →
        (∀ x ∈ K, ∀ y ∈ K, |iteratedDeriv 4 X y - iteratedDeriv 4 X x| ≤ B * |y - x| ^ α) →
        (∀ j ≤ (3 : ℕ), ∀ x ∈ K,
          |iteratedDeriv j r x| ≤ B * min 1 ε ^ min 4 (4 + α - (j : ℝ))) →
        JetBounds K 2 α (C * ε ^ 2) (normalizedClosure X r ε q) := by
  obtain ⟨C, hC, hBound⟩ := exists_normalized_closure_jets_bound_of_thirdDeriv hB hα hα₁
  refine ⟨C, hC, ?_⟩
  intro K X r ε q hK hBox hε hq hX hR hXpt hXinc hRpt
  have hr₂ : ∀ x ∈ K, ContDiffAt ℝ 2 r x := fun x hx => (hR x hx).of_le (by norm_num)
  have hrD : ∀ x ∈ K, HasDerivWithinAt (iteratedDeriv 2 r) (iteratedDeriv 3 r x) K x :=
    fun x hx => (hasDerivAt_jet (hR x hx) (by decide)).hasDerivWithinAt
  exact hBound hK hBox hε hq hX hr₂ hrD hXpt hXinc hRpt

end DropFormation.Manuscript.S06.Prop01ClosureJets
