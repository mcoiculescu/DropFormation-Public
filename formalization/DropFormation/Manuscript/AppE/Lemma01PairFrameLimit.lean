import DropFormation.Manuscript.AppE.Lemma01PairCoordinate
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The single Eulerian frame for both labels

The frozen pair estimate uses one frame with its origin at the first label.
The second symmetric difference is taken at the Eulerian coordinate of the
second label in that frame. Both shifts converge with the same radius.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairFrameLimit

open Filter Set
open scoped Topology

/-- The second position is specified by its exact volume-label separation.
Uniform convergence of the frame then controls its translated differences. -/
theorem tendstoUniformlyOn_shiftedFrame {X : Type*} {S : Set X}
    {Y : ℕ → X → ℝ → ℝ} {center radius : X → ℝ} {τ : ℕ → X → ℝ}
    {d : ℕ → ℝ} {D B : ℝ} (hB : 0 ≤ B)
    (hτ : ∀ n x, x ∈ S → |τ n x| ≤ B)
    (hLabel : ∀ n x, x ∈ S → Y n x (τ n x) = center x + d n)
    (hd : Tendsto d atTop (𝓝 D))
    (hFrame : ∀ R : ℝ, 0 < R → TendstoUniformlyOn
      (fun n (p : X × ℝ) => Y n p.1 p.2)
      (fun p => center p.1 + radius p.1 * p.2) atTop (S ×ˢ Icc (-R) R))
    (w : ℝ) : TendstoUniformlyOn (fun n x => Y n x (τ n x + w))
      (fun x => center x + D + radius x * w) atTop S := by
  let R := B + |w| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hThird : 0 < ε / 3 := by positivity
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFrame R hR)) (ε / 3) hThird,
    (Metric.tendsto_nhds.mp hd) (ε / 3) hThird] with n hF hDn x hx
  have hIn (v : ℝ) (hv : |v| ≤ B + |w|) : v ∈ Icc (-R) R :=
    abs_le.mp (hv.trans (by dsimp only [R]; linarith))
  have hNear₀ := hF (x, τ n x) ⟨hx, hIn _ ((hτ n x hx).trans
    (le_add_of_nonneg_right (abs_nonneg w)))⟩
  have hNear₁ := hF (x, τ n x + w) ⟨hx, hIn _ ((abs_add_le _ _).trans
    (add_le_add (hτ n x hx) le_rfl))⟩
  have hErr₀ : |center x + radius x * τ n x - Y n x (τ n x)| < ε / 3 := by
    simpa only [Real.dist_eq] using hNear₀
  have hErr₁ : |center x + radius x * (τ n x + w) - Y n x (τ n x + w)| < ε / 3 := by
    simpa only [Real.dist_eq] using hNear₁
  have hSep : |D - d n| < ε / 3 := by rwa [abs_sub_comm, ← Real.dist_eq]
  have hEq : center x + D + radius x * w - Y n x (τ n x + w) =
      (center x + radius x * (τ n x + w) - Y n x (τ n x + w)) -
      (center x + radius x * τ n x - Y n x (τ n x)) + (D - d n) := by
    rw [hLabel n x hx]
    ring
  rw [Real.dist_eq, hEq]
  refine (abs_add_le _ _).trans_lt ?_
  linarith only [abs_sub (center x + radius x * (τ n x + w) - Y n x (τ n x + w))
    (center x + radius x * τ n x - Y n x (τ n x)), hErr₀, hErr₁, hSep]

/-- A locally uniform profile limit can be evaluated at the converging
spatial positions of either frame center, keeping the same clock. -/
theorem tendstoUniformlyOn_historyProfile_inFrame {S : Set (ℝ × ℝ)}
    {Z : ℕ → ℝ × ℝ → ℝ} {z : ℝ × ℝ → ℝ} {F : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hS : IsCompact S) (hz : ContinuousOn z S) (hf : Continuous f)
    (hZ : TendstoUniformlyOn Z z atTop S) (hF : TendstoLocallyUniformly F f atTop) :
    TendstoUniformlyOn (fun n p => F n (p.1, Z n p)) (fun p => f (p.1, z p)) atTop S := by
  let Y (n : ℕ) (p : ℝ × ℝ) := (p.1, Z n p)
  let y (p : ℝ × ℝ) := (p.1, z p)
  have hy : ContinuousOn y S := continuous_fst.continuousOn.prodMk hz
  have hY : TendstoUniformlyOn Y y atTop S := by
    rw [Metric.tendstoUniformlyOn_iff] at hZ ⊢
    intro ε hε
    filter_upwards [hZ ε hε] with n hn p hp
    change dist (p.1, z p) (p.1, Z n p) < ε
    rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    exact hn p hp
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn hy
  let C := Metric.closedBall (0 : ℝ × ℝ) (B + 1)
  have hC : IsCompact C := isCompact_closedBall _ _
  have hyC (p : ℝ × ℝ) (hp : p ∈ S) : y p ∈ C := by
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    exact (hB p hp).trans (by linarith)
  have hYC : ∀ᶠ n in atTop, ∀ p ∈ S, Y n p ∈ C := by
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hY) 1 zero_lt_one] with n hn p hp
    apply Metric.mem_closedBall.mpr
    calc
      _ ≤ dist (Y n p) (y p) + dist (y p) 0 := dist_triangle _ _ _
      _ ≤ 1 + B := add_le_add (by rw [dist_comm]; exact (hn p hp).le)
        (by simpa only [dist_zero_right] using hB p hp)
      _ = _ := add_comm _ _
  exact Lemma01PairCoordinate.tendstoUniformlyOn_profile_in_frame hC hf.continuousOn hYC hyC hY
    (tendstoLocallyUniformly_iff_forall_isCompact.mp hF C hC)

/-- The unhalved symmetric second difference in the Eulerian frame. -/
noncomputable def frameSymmetricDifference (g : ℝ → ℝ) (x w : ℝ) : ℝ :=
  g (x + w) + g (x - w) - 2 * g x

/-- The difference of the two frame terms converges at each fixed kernel
displacement. The common limiting shift is the rescaled radius times that
displacement, and the centers differ by the limiting signed separation. -/
theorem tendstoUniformlyOn_framePairDifference {S : Set (ℝ × ℝ)}
    {Y : ℕ → ℝ × ℝ → ℝ → ℝ} {radius : ℝ × ℝ → ℝ} {τ : ℕ → ℝ × ℝ → ℝ}
    {d : ℕ → ℝ} {D B : ℝ} {F : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ}
    (hS : IsCompact S) (hRadius : ContinuousOn radius S) (hf : Continuous f)
    (hF : TendstoLocallyUniformly F f atTop) (hB : 0 ≤ B)
    (hτ : ∀ n p, p ∈ S → |τ n p| ≤ B)
    (hZero : ∀ n p, p ∈ S → Y n p 0 = p.2)
    (hLabel : ∀ n p, p ∈ S → Y n p (τ n p) = p.2 + d n) (hd : Tendsto d atTop (𝓝 D))
    (hFrame : ∀ R : ℝ, 0 < R → TendstoUniformlyOn
      (fun n (p : (ℝ × ℝ) × ℝ) => Y n p.1 p.2)
      (fun p => p.1.2 + radius p.1 * p.2) atTop (S ×ˢ Icc (-R) R)) (w : ℝ) :
    TendstoUniformlyOn (fun n p =>
      let g := fun v => F n (p.1, Y n p v)
      frameSymmetricDifference g 0 w - frameSymmetricDifference g (τ n p) w)
      (fun p =>
        let g := fun y => f (p.1, y)
        frameSymmetricDifference g p.2 (radius p * w) -
          frameSymmetricDifference g (p.2 + D) (radius p * w)) atTop S := by
  have hFirst (v : ℝ) : TendstoUniformlyOn (fun n p => F n (p.1, Y n p v))
      (fun p => f (p.1, p.2 + radius p * v)) atTop S := by
    apply tendstoUniformlyOn_historyProfile_inFrame hS
      (continuous_snd.continuousOn.fun_add (hRadius.fun_mul continuousOn_const)) hf _ hF
    simpa only [zero_add, add_zero] using tendstoUniformlyOn_shiftedFrame
      (B := 0) (τ := fun _ _ => 0) (d := fun _ => 0) (D := 0)
      le_rfl (fun _ _ _ => abs_zero.le) (fun n p hp => by simpa only [add_zero] using hZero n p hp)
      (tendsto_const_nhds (x := (0 : ℝ))) hFrame v
  have hSecond (v : ℝ) : TendstoUniformlyOn (fun n p => F n (p.1, Y n p (τ n p + v)))
      (fun p => f (p.1, p.2 + D + radius p * v)) atTop S :=
    tendstoUniformlyOn_historyProfile_inFrame hS
      ((continuous_snd.add continuous_const).continuousOn.add (hRadius.mul continuousOn_const))
      hf (tendstoUniformlyOn_shiftedFrame hB hτ hLabel hd hFrame v) hF
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hδ : 0 < ε / 10 := by positivity
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp (hFirst w)) (ε / 10) hδ,
    (Metric.tendstoUniformlyOn_iff.mp (hFirst (-w))) (ε / 10) hδ,
    (Metric.tendstoUniformlyOn_iff.mp (hFirst 0)) (ε / 10) hδ,
    (Metric.tendstoUniformlyOn_iff.mp (hSecond w)) (ε / 10) hδ,
    (Metric.tendstoUniformlyOn_iff.mp (hSecond (-w))) (ε / 10) hδ,
    (Metric.tendstoUniformlyOn_iff.mp (hSecond 0)) (ε / 10) hδ] with n h₁ h₂ h₀ h₃ h₄ h₅ p hp
  let g (v : ℝ) := F n (p.1, Y n p v)
  let g₀ (y : ℝ) := f (p.1, y)
  let r := radius p
  let x := p.2
  let t := τ n p
  let A := g₀ (x + r * w) - g w
  let B₁ := g₀ (x - r * w) - g (-w)
  let C := g₀ x - g 0
  let A' := g₀ (x + D + r * w) - g (t + w)
  let B' := g₀ (x + D - r * w) - g (t - w)
  let C' := g₀ (x + D) - g t
  have hA : |A| < ε / 10 := by simpa only [A, g, g₀, r, x, Real.dist_eq] using h₁ p hp
  have hB₁ : |B₁| < ε / 10 := by
    simpa only [B₁, g, g₀, r, x, mul_neg, sub_eq_add_neg, Real.dist_eq] using h₂ p hp
  have hC : |C| < ε / 10 := by simpa only [C, g, g₀, x, mul_zero, add_zero, Real.dist_eq] using h₀ p hp
  have hA' : |A'| < ε / 10 := by simpa only [A', g, g₀, r, x, t, Real.dist_eq] using h₃ p hp
  have hB' : |B'| < ε / 10 := by
    simpa only [B', g, g₀, r, x, t, mul_neg, sub_eq_add_neg, Real.dist_eq] using h₄ p hp
  have hC' : |C'| < ε / 10 := by
    simpa only [C', g, g₀, x, t, mul_zero, add_zero, Real.dist_eq] using h₅ p hp
  change dist (frameSymmetricDifference g₀ x (r * w) - frameSymmetricDifference g₀ (x + D) (r * w))
    (frameSymmetricDifference g 0 w - frameSymmetricDifference g t w) < ε
  have hEq : (frameSymmetricDifference g₀ x (r * w) - frameSymmetricDifference g₀ (x + D) (r * w)) -
      (frameSymmetricDifference g 0 w - frameSymmetricDifference g t w) =
      (A + B₁ - 2 * C) - (A' + B' - 2 * C') := by
    simp only [frameSymmetricDifference, A, B₁, C, A', B', C', zero_add, zero_sub]
    ring
  rw [Real.dist_eq, hEq]
  have hTri (a b c : ℝ) : |a + b - 2 * c| ≤ |a| + |b| + 2 * |c| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact add_le_add (abs_add_le a b) le_rfl
  have hEst := (abs_sub _ _).trans (add_le_add (hTri A B₁ C) (hTri A' B' C'))
  linarith only [hEst, hA, hB₁, hC, hA', hB', hC', hε]

/-- A symmetric difference about the second coordinate in the same frame
has the quadratic bound supplied by the second derivative there. -/
theorem symmetricDifference_quadratic_bound_at {g g₁ g₂ : ℝ → ℝ} {x w M : ℝ}
    (hg : ∀ y ∈ Icc (x - |w|) (x + |w|), HasDerivAt g (g₁ y) y)
    (hg₁ : ∀ y ∈ Icc (x - |w|) (x + |w|), HasDerivAt g₁ (g₂ y) y)
    (hM : ∀ y ∈ Icc (x - |w|) (x + |w|), |g₂ y| ≤ M) :
    |g (x + w) + g (x - w) - 2 * g x| ≤ 2 * M * w ^ (2 : ℕ) := by
  have hI (v : ℝ) (hv : v ∈ Icc (-|w|) |w|) : x + v ∈ Icc (x - |w|) (x + |w|) :=
    ⟨by linarith only [hv.1], by linarith only [hv.2]⟩
  have hShift (v : ℝ) : HasDerivAt (fun z : ℝ => x + z) 1 v :=
    (hasDerivAt_id' v).const_add x
  have hG (v : ℝ) (hv : v ∈ Icc (-|w|) |w|) :
      HasDerivAt (fun z => g (x + z)) (g₁ (x + v)) v := by
    simpa only [Function.comp_def, mul_one] using (hg _ (hI v hv)).comp v (hShift v)
  have hG₁ (v : ℝ) (hv : v ∈ Icc (-|w|) |w|) :
      HasDerivAt (fun z => g₁ (x + z)) (g₂ (x + v)) v := by
    simpa only [Function.comp_def, mul_one] using (hg₁ _ (hI v hv)).comp v (hShift v)
  simpa only [add_zero, sub_eq_add_neg] using
    Lemma01PairCoordinate.symmetricDifference_quadratic_bound hG hG₁ (fun v hv => hM _ (hI v hv))

open Lemma01PairCoordinate

/-- The same frame controls the contribution near zero at its second
center using the chain rule for the rescaled profile. -/
theorem frame_symmetricDifference_quadratic_at {f f₁ f₂ h h₁ : ℝ → ℝ} {x ρ τ w M : ℝ}
    (hh : Continuous h) (hh₁ : ∀ v ∈ Icc (τ - |w|) (τ + |w|), HasDerivAt h (h₁ v) v)
    (hf : ∀ s, HasDerivAt f (f₁ s) s) (hf₁ : ∀ s, HasDerivAt f₁ (f₂ s) s)
    (hM : ∀ v ∈ Icc (τ - |w|) (τ + |w|),
      |f₂ (frameLabel x ρ h v) * (ρ * h v ^ (2 : ℕ)) ^ (2 : ℕ) +
        f₁ (frameLabel x ρ h v) * (2 * ρ * h v * h₁ v)| ≤ M) :
    |f (frameLabel x ρ h (τ + w)) + f (frameLabel x ρ h (τ - w)) -
      2 * f (frameLabel x ρ h τ)| ≤ 2 * M * w ^ (2 : ℕ) := by
  let Y := frameLabel x ρ h
  let F := f ∘ Y
  let F₁ (v : ℝ) := f₁ (Y v) * (ρ * h v ^ (2 : ℕ))
  let F₂ (v : ℝ) := f₂ (Y v) * (ρ * h v ^ (2 : ℕ)) ^ (2 : ℕ) +
    f₁ (Y v) * (2 * ρ * h v * h₁ v)
  have hF (v : ℝ) : HasDerivAt F (F₁ v) v :=
    (hf (Y v)).comp v (hasDerivAt_frameLabel hh)
  have hF₁ (v : ℝ) (hv : v ∈ Icc (τ - |w|) (τ + |w|)) : HasDerivAt F₁ (F₂ v) v := by
    have hPow := ((hh₁ v hv).pow 2).const_mul ρ
    refine (((hf₁ (Y v)).comp v (hasDerivAt_frameLabel hh)).mul hPow).congr_deriv ?_
    norm_num [F₂, Y]
    ring
  exact symmetricDifference_quadratic_bound_at (fun v _ => hF v) hF₁ hM

/-- The polynomial envelope from the cubic frame map remains uniform at a
second Eulerian coordinate in a bounded set. -/
theorem frame_symmetricDifference_polynomial_at {f h : ℝ → ℝ}
    {x ρ A τ B w : ℝ} {p : ℕ} (hA : 0 ≤ A) (hB : |τ| ≤ B)
    (hHeight : ∀ v, |h v| ≤ 1 + |v|) (hf : ∀ s, |f s| ≤ A * (1 + |s|) ^ p) :
    |f (frameLabel x ρ h (τ + w)) + f (frameLabel x ρ h (τ - w)) -
      2 * f (frameLabel x ρ h τ)| ≤
      4 * (A * (1 + |x| + |ρ|) ^ p * (1 + B) ^ (3 * p)) * (1 + |w|) ^ (3 * p) := by
  let Y := frameLabel x ρ h
  let C := A * (1 + |x| + |ρ|) ^ p * (1 + B) ^ (3 * p) * (1 + |w|) ^ (3 * p)
  have hB₀ : 0 ≤ B := (abs_nonneg τ).trans hB
  have hY (v : ℝ) : 1 + |Y v| ≤ (1 + |x| + |ρ|) * (1 + |v|) ^ (3 : ℕ) := by
    have hDisp := frameLabel_displacement_le (x := x) (ρ := ρ) (w := v) (fun u _ => hHeight u)
    change |Y v - x| ≤ |ρ| * (1 + |v|) ^ (3 : ℕ) at hDisp
    have hPower : 1 ≤ (1 + |v|) ^ (3 : ℕ) :=
      one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
    have hTri := abs_add_le x (Y v - x)
    rw [show x + (Y v - x) = Y v by ring] at hTri
    calc
      _ ≤ 1 + |x| + |ρ| * (1 + |v|) ^ (3 : ℕ) := by linarith only [hTri, hDisp]
      _ ≤ (1 + |x|) * (1 + |v|) ^ (3 : ℕ) + |ρ| * (1 + |v|) ^ (3 : ℕ) :=
        add_le_add (le_mul_of_one_le_right (by positivity) hPower) le_rfl
      _ = _ := by ring
  have hResult (v : ℝ) (hv : |v| ≤ B + |w|) : |f (Y v)| ≤ C := by
    have hv' : 1 + |v| ≤ (1 + B) * (1 + |w|) := by
      nlinarith only [hv, mul_nonneg hB₀ (abs_nonneg w)]
    have h₁ := pow_le_pow_left₀ (show 0 ≤ 1 + |Y v| by positivity) (hY v) p
    have h₂ := pow_le_pow_left₀ (show 0 ≤ 1 + |v| by positivity) hv' (3 * p)
    calc
      _ ≤ A * (1 + |Y v|) ^ p := hf _
      _ ≤ A * ((1 + |x| + |ρ|) * (1 + |v|) ^ (3 : ℕ)) ^ p :=
        mul_le_mul_of_nonneg_left h₁ hA
      _ = (A * (1 + |x| + |ρ|) ^ p) * (1 + |v|) ^ (3 * p) := by
        rw [mul_pow, ← mul_assoc, ← pow_mul]
      _ ≤ (A * (1 + |x| + |ρ|) ^ p) * ((1 + B) * (1 + |w|)) ^ (3 * p) :=
        mul_le_mul_of_nonneg_left h₂ (by positivity)
      _ = C := by simp only [C, mul_pow, mul_assoc]
  have hPos : |f (Y (τ + w))| ≤ C := hResult _ ((abs_add_le _ _).trans (add_le_add hB le_rfl))
  have hNeg : |f (Y (τ - w))| ≤ C := hResult _ ((abs_sub _ _).trans (add_le_add hB le_rfl))
  have hMid : |f (Y τ)| ≤ C := hResult _ (hB.trans (le_add_of_nonneg_right (abs_nonneg w)))
  change |f (Y (τ + w)) + f (Y (τ - w)) - 2 * f (Y τ)| ≤ _
  calc
    _ ≤ |f (Y (τ + w))| + |f (Y (τ - w))| + 2 * |f (Y τ)| := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact add_le_add (abs_add_le _ _) le_rfl
    _ ≤ 4 * C := by linarith only [hPos, hNeg, hMid]
    _ = _ := by dsimp only [C]; ring

end DropFormation.Manuscript.AppE.Lemma01PairFrameLimit
