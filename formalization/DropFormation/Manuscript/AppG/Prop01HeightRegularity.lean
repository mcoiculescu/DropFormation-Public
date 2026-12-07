import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Topology.MetricSpace.Holder
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Tactic.Linarith

/-!
# Exterior height regularity in Proposition G.1

On the larger compact exterior interval, bounded and equicontinuous
derivatives form a precompact family. The limiting height identifies its
only possible derivative limit on the interior.
-/

namespace DropFormation.Manuscript.AppG.Prop01HeightRegularity

open Filter Function Set
open scoped BoundedContinuousFunction ContDiff ENNReal NNReal Topology

private noncomputable def extendInterval {a b : ℝ} (q : Icc a b →ᵇ ℝ) (x : ℝ) : ℝ := by
  classical
  exact if hx : x ∈ Icc a b then q ⟨x, hx⟩ else 0

private theorem extendInterval_apply {a b : ℝ} (q : Icc a b →ᵇ ℝ) {x : ℝ} (hx : x ∈ Icc a b) :
    extendInterval q x = q ⟨x, hx⟩ := by
  classical
  simp only [extendInterval, dite_eq_left hx]

private theorem continuousOn_extendInterval {a b : ℝ} (q : Icc a b →ᵇ ℝ) :
    ContinuousOn (extendInterval q) (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have hEq : (Icc a b).domRestrict (extendInterval q) = q :=
    funext fun x => extendInterval_apply q x.2
  simpa only [hEq] using q.continuous

private theorem lipschitzFamily_compact {a b M N : ℝ} (hN : 0 ≤ N) :
    IsCompact (closure {q : Icc a b →ᵇ ℝ | (∀ x, |q x| ≤ M) ∧ LipschitzWith (Real.toNNReal N) q}) := by
  let A : Set (Icc a b →ᵇ ℝ) := {q | (∀ x, |q x| ≤ M) ∧ LipschitzWith (Real.toNNReal N) q}
  let _ : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-M) M) isCompact_Icc A
  · intro q x hq
    exact abs_le.mp (hq.1 x)
  · intro x
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    have hN₁ : 0 < N + 1 := add_pos_of_nonneg_of_pos hN zero_lt_one
    refine ⟨ε / (N + 1), div_pos hε hN₁, ?_⟩
    intro y hy q
    have hLip := q.2.2.dist_le_mul x y
    rw [Real.coe_toNNReal _ hN] at hLip
    exact hLip.trans_lt <| calc
      N * dist x y ≤ (N + 1) * dist x y :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
      _ < (N + 1) * (ε / (N + 1)) := mul_lt_mul_of_pos_left ((dist_comm x y).trans_lt hy) hN₁
      _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hN₁.ne']

/-- Relative compactness and uniqueness of every derivative cluster point
give convergence of the full derivative family on the interior interval. -/
theorem deriv_uniform_of_compactness {ι : Type*} {l : Filter ι} [l.NeBot]
    {f g : ι → ℝ → ℝ} {F : ℝ → ℝ} {a b M N : ℝ}
    (hab : a < b) (hN : 0 ≤ N)
    (hg : ∀ᶠ t in l, (∀ x ∈ Icc a b, |g t x| ≤ M) ∧
      LipschitzOnWith (Real.toNNReal N) (g t) (Icc a b))
    (hDeriv : ∀ᶠ t in l, ∀ x ∈ Ioo a b, HasDerivAt (f t) (g t x) x)
    (hLim : ∀ x ∈ Ioo a b, Tendsto (fun t => f t x) l (𝓝 (F x))) :
    (∀ x ∈ Ioo a b, DifferentiableAt ℝ F x) ∧
      TendstoUniformlyOn g (deriv F) l (Ioo a b) ∧
      LipschitzOnWith (Real.toNNReal N) (deriv F) (Ioo a b) := by
  classical
  let J := Icc a b
  let good := fun t => (∀ x ∈ J, |g t x| ≤ M) ∧ LipschitzOnWith (Real.toNNReal N) (g t) J
  let packGood (t : ι) (ht : good t) : J →ᵇ ℝ :=
    ⟨⟨fun x => g t x, ht.2.to_restrict.continuous⟩, ⟨2 * M, fun x y => by
      simp only [Real.dist_eq]
      exact (abs_sub _ _).trans ((add_le_add (ht.1 x x.2) (ht.1 y y.2)).trans_eq (two_mul _).symm)⟩⟩
  let pack (t : ι) : J →ᵇ ℝ := if ht : good t then packGood t ht else 0
  have hEval (t : ι) (ht : good t) (x : J) : pack t x = g t x := by
    change (if h : good t then packGood t h else 0) x = packGood t ht x
    rw [dite_eq_left ht]
  let A : Set (J →ᵇ ℝ) := {q | (∀ x, |q x| ≤ M) ∧ LipschitzWith (Real.toNNReal N) q}
  have hA : IsCompact (closure A) := lipschitzFamily_compact hN
  have hPack (t : ι) (ht : good t) : pack t ∈ A := by
    refine ⟨fun x => ?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    · rw [hEval t ht x]
      exact ht.1 x x.2
    · rw [hEval t ht x, hEval t ht y]
      exact ht.2.dist_le_mul x x.2 y y.2
  have hEventually : ∀ᶠ t in l, pack t ∈ closure A :=
    hg.mono fun t ht => subset_closure (hPack t ht)
  have unpack {l' : Filter ι} (hl' : l' ≤ l) {q : J →ᵇ ℝ} (hq : Tendsto pack l' (𝓝 q)) :
      TendstoUniformlyOn g (extendInterval q) l' J := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hNear := Metric.tendstoUniformly_iff.mp
      (BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hq) ε hε
    filter_upwards [hg.filter_mono hl', hNear] with t ht hεt x hx
    rw [extendInterval_apply q hx, ← hEval t ht ⟨x, hx⟩]
    exact hεt ⟨x, hx⟩
  have identify (q : J →ᵇ ℝ) (hq : MapClusterPt q l pack) (x : ℝ) (hx : x ∈ Ioo a b) :
      HasDerivAt F (extendInterval q x) x := by
    let l' := l ⊓ comap pack (𝓝 q)
    have _ : l'.NeBot := by
      apply (map_neBot_iff pack).mp
      rw [Filter.push_pull, inf_comm]
      exact hq.clusterPt.neBot
    have hT : Tendsto pack l' (𝓝 q) := tendsto_iff_comap.mpr inf_le_right
    exact hasDerivAt_of_tendstoUniformlyOn isOpen_Ioo ((unpack inf_le_left hT).mono Ioo_subset_Icc_self)
      (hDeriv.filter_mono inf_le_left) (fun y hy => (hLim y hy).mono_left inf_le_left) hx
  obtain ⟨q₀, -, hq₀⟩ := hA.exists_mapClusterPt (le_principal_iff.mpr (mem_map.mpr hEventually))
  have hT : Tendsto pack l (𝓝 q₀) := by
    apply hA.tendsto_nhds_of_unique_mapClusterPt hEventually
    intro q _ hq
    have hEq : EqOn (extendInterval q) (extendInterval q₀) (Ioo a b) := fun x hx =>
      ((identify q hq x hx).deriv.symm.trans (identify q₀ hq₀ x hx).deriv)
    have hEqJ := hEq.of_subset_closure (continuousOn_extendInterval q) (continuousOn_extendInterval q₀)
      Ioo_subset_Icc_self (by rw [closure_Ioo hab.ne])
    ext x
    exact (extendInterval_apply q x.2).symm.trans ((hEqJ x.2).trans (extendInterval_apply q₀ x.2))
  have hUni : TendstoUniformlyOn g (deriv F) l (Ioo a b) :=
    ((unpack le_rfl hT).mono Ioo_subset_Icc_self).congr_right
      (fun x hx => (identify q₀ hq₀ x hx).deriv.symm)
  refine ⟨fun x hx => (identify q₀ hq₀ x hx).differentiableAt, hUni, ?_⟩
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro x hx y hy
  exact le_of_tendsto ((hUni.tendsto_at hx).dist (hUni.tendsto_at hy)) <|
    hg.mono fun _ ht => ht.2.dist_le_mul x (Ioo_subset_Icc_self hx) y (Ioo_subset_Icc_self hy)

/-- Compactness on the closed interval supplies all derivatives of the limit
on its interior, including a Lipschitz bound for the last derivative. -/
theorem compactness_iterated_derivatives {ι : Type*} {l : Filter ι} [l.NeBot]
    {h : ι → ℝ → ℝ} {H : ℝ → ℝ} {a b M : ℝ} {k : ℕ} (hab : a < b) (hM : 0 ≤ M)
    (hReg : ∀ᶠ t in l, ∀ x ∈ Icc a b, ∀ j : ℕ, j < k + 1 →
      DifferentiableAt ℝ (iteratedDeriv j (h t)) x)
    (hBound : ∀ᶠ t in l, ∀ x ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ k + 1 →
      |iteratedDeriv j (h t) x| ≤ M)
    (hLim : TendstoUniformlyOn h H l (Ioo a b)) :
    ContDiffOn ℝ (k : ℕ∞ω) H (Ioo a b) ∧
      (∀ j : ℕ, j ≤ k → TendstoUniformlyOn (fun t => iteratedDeriv j (h t))
        (iteratedDeriv j H) l (Ioo a b)) ∧
      ∀ j : ℕ, 1 ≤ j → j ≤ k →
        LipschitzOnWith (Real.toNNReal M) (iteratedDeriv j H) (Ioo a b) := by
  have hStep (j : ℕ) (hj : j < k)
      (hjlim : TendstoUniformlyOn (fun t => iteratedDeriv j (h t))
        (iteratedDeriv j H) l (Ioo a b)) :
      (∀ x ∈ Ioo a b, DifferentiableAt ℝ (iteratedDeriv j H) x) ∧
        TendstoUniformlyOn (fun t => iteratedDeriv (j + 1) (h t))
          (iteratedDeriv (j + 1) H) l (Ioo a b) ∧
        LipschitzOnWith (Real.toNNReal M) (iteratedDeriv (j + 1) H) (Ioo a b) := by
    have hData : ∀ᶠ t in l,
        (∀ x ∈ Icc a b, |iteratedDeriv (j + 1) (h t) x| ≤ M) ∧
          LipschitzOnWith (Real.toNNReal M) (iteratedDeriv (j + 1) (h t)) (Icc a b) := by
      filter_upwards [hReg, hBound] with t ht hbt
      refine ⟨fun x hx => hbt x hx (j + 1) (by omega) (by omega), ?_⟩
      refine (convex_Icc a b).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
        (f' := iteratedDeriv ((j + 1) + 1) (h t)) ?_ ?_
      · intro x hx
        rw [iteratedDeriv_succ (n := j + 1)]
        exact (ht x hx (j + 1) (by omega)).hasDerivAt.hasDerivWithinAt
      · intro x hx
        rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hM, Real.norm_eq_abs]
        exact hbt x hx ((j + 1) + 1) (by omega) (by omega)
    have hDeriv : ∀ᶠ t in l, ∀ x ∈ Ioo a b,
        HasDerivAt (iteratedDeriv j (h t)) (iteratedDeriv (j + 1) (h t) x) x := by
      filter_upwards [hReg] with t ht x hx
      rw [iteratedDeriv_succ (n := j)]
      exact (ht x (Ioo_subset_Icc_self hx) j (by omega)).hasDerivAt
    simpa only [iteratedDeriv_succ] using
      deriv_uniform_of_compactness hab hM hData hDeriv (fun _ hx => hjlim.tendsto_at hx)
  have hConv : ∀ j : ℕ, j ≤ k → TendstoUniformlyOn (fun t => iteratedDeriv j (h t))
      (iteratedDeriv j H) l (Ioo a b) := by
    intro j
    induction j with
    | zero =>
      intro _
      simpa only [iteratedDeriv_zero] using hLim
    | succ j ih =>
      intro hj
      have hj' : j < k := by omega
      exact (hStep j hj' (ih hj'.le)).2.1
  refine ⟨?_, hConv, ?_⟩
  · have hOpen : IsOpen (Ioo a b) := isOpen_Ioo
    apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hOpen.uniqueDiffOn).2
    constructor
    · intro j hj
      have hCont : ∀ᶠ t in l, ContinuousOn (iteratedDeriv j (h t)) (Ioo a b) := by
        filter_upwards [hReg] with t ht x hx
        exact (ht x (Ioo_subset_Icc_self hx) j (by omega)).continuousAt.continuousWithinAt
      exact ((hConv j hj).continuousOn hCont.frequently).congr
        (iteratedDerivWithin_of_isOpen hOpen)
    · intro j hj
      have hDiff : DifferentiableOn ℝ (iteratedDeriv j H) (Ioo a b) := fun x hx =>
        ((hStep j hj (hConv j hj.le)).1 x hx).differentiableWithinAt
      exact hDiff.congr (iteratedDerivWithin_of_isOpen hOpen)
  · intro j hj₀ hj₁
    cases j with
    | zero => omega
    | succ j =>
      have hj : j < k := by omega
      exact (hStep j hj (hConv j hj.le)).2.2

/-- On any smaller closed exterior interval, the heights converge through four
space derivatives. The limiting fourth derivative is Lipschitz on the larger
open interval and is Hölder continuous on the smaller one. -/
theorem exterior_c4_holder_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {h : ι → ℝ → ℝ} {H : ℝ → ℝ} {a b u v M : ℝ} (hab : a < b) (hM : 0 ≤ M)
    (hSmall : Icc u v ⊆ Ioo a b)
    (hReg : ∀ᶠ t in l, ∀ x ∈ Icc a b, ∀ j : ℕ, j < 5 →
      DifferentiableAt ℝ (iteratedDeriv j (h t)) x)
    (hBound : ∀ᶠ t in l, ∀ x ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
      |iteratedDeriv j (h t) x| ≤ M)
    (hLim : TendstoUniformlyOn h H l (Ioo a b)) :
    ContDiffOn ℝ 4 H (Ioo a b) ∧
      (∀ j : ℕ, j ≤ 4 → TendstoUniformlyOn (fun t => iteratedDeriv j (h t))
        (iteratedDeriv j H) l (Icc u v)) ∧
      LipschitzOnWith (Real.toNNReal M) (iteratedDeriv 4 H) (Ioo a b) ∧
      ∀ α : ℝ≥0, 0 < α → α < 1 → ∃ C : ℝ≥0,
        HolderOnWith C α (iteratedDeriv 4 H) (Icc u v) := by
  obtain ⟨hC, hConv, hLip⟩ := compactness_iterated_derivatives (k := 4) hab hM
    (by simpa using hReg) (by simpa using hBound) hLim
  have hLip₄ := hLip 4 (by decide) le_rfl
  refine ⟨hC, fun j hj => (hConv j hj).mono hSmall, hLip₄, ?_⟩
  intro α _ hα
  let D : ℝ≥0 := Real.toNNReal (b - a)
  have hD : ∀ x ∈ Icc u v, ∀ y ∈ Icc u v, edist x y ≤ (D : ℝ≥0∞) := by
    intro x hx y hy
    have hx' := hSmall hx
    have hy' := hSmall hy
    rw [edist_dist, ← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.dist_eq, abs_le, show (D : ℝ) = b - a from Real.coe_toNNReal _ (sub_nonneg.mpr hab.le)]
    constructor <;> linarith only [hx'.1, hx'.2, hy'.1, hy'.2]
  exact ⟨_, (hLip₄.mono hSmall).holderOnWith.of_le hD hα.le⟩

/-- A positive continuous height limit on a compact exterior set supplies a
common positive lower bound for all late heights there. -/
theorem eventually_height_lower_bound_on_compact {ι : Type*} {l : Filter ι}
    {h : ι → ℝ → ℝ} {H : ℝ → ℝ} {K : Set ℝ} (hK : IsCompact K)
    (hCont : ContinuousOn H K) (hPos : ∀ x ∈ K, 0 < H x)
    (hLim : TendstoUniformlyOn h H l K) :
    ∃ ρ > 0, ∀ᶠ t in l, ∀ x ∈ K, ρ ≤ h t x := by
  obtain ⟨m, hm, hMin⟩ := hK.exists_forall_le' hCont hPos
  refine ⟨m / 2, half_pos hm, ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hLim (m / 2) (half_pos hm)] with t ht x hx
  have hDiff : |H x - h t x| < m / 2 := by
    simpa only [Real.dist_eq] using ht x hx
  linarith only [(abs_lt.mp hDiff).2, hMin x hx]

/-- The manuscript's (a_j=h^{j-1}\partial_z^j h) bounds control ordinary
Eulerian derivatives on any set with a positive late lower height. Here
`A t j x` is the jet evaluated at the inverse lift of the Eulerian point. -/
theorem eulerian_derivative_bounds_of_scaled_jets {ι : Type*} {l : Filter ι}
    {h : ι → ℝ → ℝ} {A : ι → ℕ → ℝ → ℝ} {K : Set ℝ} {ρ B : ℝ} (hρ : 0 < ρ) (hB : 0 ≤ B)
    (hHeight : ∀ᶠ t in l, ∀ x ∈ K, ρ ≤ h t x)
    (hScaled : ∀ᶠ t in l, ∀ x ∈ K, ∀ j : ℕ, 1 ≤ j → j ≤ 5 → |A t j x| ≤ B)
    (hJet : ∀ᶠ t in l, ∀ x ∈ K, ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
      A t j x = (h t x) ^ (j - 1) * iteratedDeriv j (h t) x) :
    ∃ M ≥ 0, ∀ᶠ t in l, ∀ x ∈ K, ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
      |iteratedDeriv j (h t) x| ≤ M := by
  let r : ℝ := min ρ 1
  have hr : 0 < r := lt_min hρ zero_lt_one
  refine ⟨B / r ^ 4, div_nonneg hB (pow_nonneg hr.le _), ?_⟩
  filter_upwards [hHeight, hScaled, hJet] with t hh ha hj x hx j hj₁ hj₅
  have hpos : 0 < h t x := hρ.trans_le (hh x hx)
  have hp : 0 < h t x ^ (j - 1) := pow_pos hpos _
  have hpmin : r ^ 4 ≤ h t x ^ (j - 1) :=
    (pow_le_pow_of_le_one hr.le (min_le_right ρ 1) (show j - 1 ≤ 4 by omega)).trans
      (pow_le_pow_left₀ hr.le ((min_le_left ρ 1).trans (hh x hx)) _)
  calc
    |iteratedDeriv j (h t) x| = |A t j x| / (h t x) ^ (j - 1) := by
      rw [hj x hx j hj₁ hj₅, abs_mul, abs_of_pos hp, mul_div_cancel_left₀ _ hp.ne']
    _ ≤ B / (h t x) ^ (j - 1) := (div_le_div_iff_of_pos_right hp).2 (ha x hx j hj₁ hj₅)
    _ ≤ B / r ^ 4 := div_le_div_of_nonneg_left hB (pow_pos hr _) hpmin

/-- The interval compactness estimates give the local exterior statements on
an arbitrary open set, including uniform convergence on every compact subset. -/
theorem exterior_c4_local_on_open {ι : Type*} {l : Filter ι} [l.NeBot]
    {h : ι → ℝ → ℝ} {H : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U)
    (hReg : ∀ a b : ℝ, a < b → Icc a b ⊆ U →
      ∀ᶠ t in l, ∀ y ∈ Icc a b, ∀ j : ℕ, j < 5 →
        DifferentiableAt ℝ (iteratedDeriv j (h t)) y)
    (hBounds : ∀ a b : ℝ, a < b → Icc a b ⊆ U →
      ∃ M ≥ 0, ∀ᶠ t in l, ∀ y ∈ Icc a b, ∀ j : ℕ, 1 ≤ j → j ≤ 5 →
        |iteratedDeriv j (h t) y| ≤ M)
    (hLim : TendstoLocallyUniformlyOn h H l U) :
    ContDiffOn ℝ 4 H U ∧
      (∀ j : ℕ, j ≤ 4 → ∀ K : Set ℝ, IsCompact K → K ⊆ U →
        TendstoUniformlyOn (fun t => iteratedDeriv j (h t)) (iteratedDeriv j H) l K) ∧
      ∀ α : ℝ≥0, 0 < α → α < 1 → ∀ x ∈ U, ∃ V ∈ 𝓝 x, V ⊆ U ∧
        ∃ C : ℝ≥0, HolderOnWith C α (iteratedDeriv 4 H) V := by
  have hLocal (x : ℝ) (hx : x ∈ U) :
      ∃ V ∈ 𝓝 x, V ⊆ U ∧ ContDiffAt ℝ 4 H x ∧
        (∀ j : ℕ, j ≤ 4 → TendstoUniformlyOn (fun t => iteratedDeriv j (h t))
          (iteratedDeriv j H) l V) ∧
        (∀ α : ℝ≥0, 0 < α → α < 1 → ∃ C : ℝ≥0, HolderOnWith C α (iteratedDeriv 4 H) V) := by
    obtain ⟨ε, hε, hBall⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
    let a := x - ε / 2
    let b := x + ε / 2
    let u := x - ε / 4
    let v := x + ε / 4
    have hab : a < b := by dsimp only [a, b]; linarith only [hε]
    have hAB : Icc a b ⊆ U := by
      intro y hy
      apply hBall
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hleft : x - ε / 2 ≤ y := hy.1
      have hright : y ≤ x + ε / 2 := hy.2
      constructor <;> linarith only [hε, hleft, hright]
    have hSmall : Icc u v ⊆ Ioo a b := by
      intro y hy
      have hleft : x - ε / 4 ≤ y := hy.1
      have hright : y ≤ x + ε / 4 := hy.2
      change x - ε / 2 < y ∧ y < x + ε / 2
      constructor <;> linarith only [hε, hleft, hright]
    have hConvAB := (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hLim
      (Icc a b) hAB isCompact_Icc
    obtain ⟨M, hM, hB⟩ := hBounds a b hab hAB
    obtain ⟨hCD, hConv, _, hHolder⟩ := exterior_c4_holder_limit hab hM hSmall
      (hReg a b hab hAB) hB (hConvAB.mono Ioo_subset_Icc_self)
    have hV : Icc u v ∈ 𝓝 x := Icc_mem_nhds (by dsimp only [u]; linarith only [hε])
      (by dsimp only [v]; linarith only [hε])
    have hN : Ioo a b ∈ 𝓝 x := Ioo_mem_nhds (by dsimp only [a]; linarith only [hε])
      (by dsimp only [b]; linarith only [hε])
    exact ⟨Icc u v, hV, hSmall.trans (Ioo_subset_Icc_self.trans hAB), hCD.contDiffAt hN,
      hConv, hHolder⟩
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨V, hV, hVU, hCD, hConv, hHolder⟩ := hLocal x hx
    exact hCD.contDiffWithinAt
  · intro j hj K hK hKU
    have hConv : TendstoLocallyUniformlyOn (fun t => iteratedDeriv j (h t))
        (iteratedDeriv j H) l U := by
      rw [Metric.tendstoLocallyUniformlyOn_iff]
      intro ε hε x hx
      obtain ⟨V, hV, hVU, hCD, hVC, hHolder⟩ := hLocal x hx
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, Metric.tendstoUniformlyOn_iff.mp (hVC j hj) ε hε⟩
    exact (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hConv K hKU hK
  · intro α hα hα₁ x hx
    obtain ⟨V, hV, hVU, hCD, hConv, hHolder⟩ := hLocal x hx
    exact ⟨V, hV, hVU, hHolder α hα hα₁⟩

end DropFormation.Manuscript.AppG.Prop01HeightRegularity
