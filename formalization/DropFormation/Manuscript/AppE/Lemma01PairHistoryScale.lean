import DropFormation.Manuscript.AppE.Lemma01PairNormalizedEquation

/-!
# The prefactor on the terminal label scale

The exponents cancel the terminal height and the slenderness factor in
the prefactor. The remaining minimum-height ratio, radius and separation
have compact ranges on the fixed history interval.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairHistoryScale

open Filter Set Lemma01Damping Lemma01PairQuotient Lemma01PairWeight Lemma01PairNormalizedEquation
open scoped Topology

noncomputable section

/-- The normalized pair weight in terms of the three rescaled scalar
parameters. -/
def historyPrefactor (u r d q α : ℝ) : ℝ :=
  Real.exp (-32 * (1 - u)) * r ^ (-q / 3) / |d| ^ α

/-- The normalized prefactor uses the terminal radius and the signed
separation. -/
theorem firstHeightPrefactor_eq_historyPrefactor {ε δ α Hstar H₁ m d : ℝ}
    (hε : 0 < ε) (hStar : 0 < Hstar) (hH : 0 < H₁) (hd : d ≠ 0) :
    let ω := 3 - δ
    let κ := 4 + α
    let q := 4 * ω - δ * α
    let b := ε * Hstar ^ ω
    let ell := Hstar ^ (3 : ℕ) * |d|
    firstHeightPrefactor ε κ q α ell b m H₁ =
      historyPrefactor (m / H₁) ((H₁ / Hstar) ^ (3 : ℕ)) d q α := by
  intro ω κ q b ell
  have hOmega : ω * κ = q + 3 * α := by dsimp only [ω, κ, q]; ring
  have hB : b ^ κ = ε ^ κ * (Hstar ^ q * Hstar ^ (3 * α)) := by
    dsimp only [b]
    rw [Real.mul_rpow hε.le (Real.rpow_nonneg hStar.le _), ← Real.rpow_mul hStar.le,
      hOmega, Real.rpow_add hStar]
  have hEll : ell ^ α = Hstar ^ (3 * α) * |d| ^ α := by
    dsimp only [ell]
    rw [Real.mul_rpow (pow_nonneg hStar.le _) (abs_nonneg _), ← Real.rpow_natCast, ← Real.rpow_mul hStar.le]
    norm_num
  have hRatio : ((H₁ / Hstar) ^ (3 : ℕ)) ^ (-q / 3) = Hstar ^ q / H₁ ^ q := by
    have hRatio₀ : 0 ≤ H₁ / Hstar := (div_pos hH hStar).le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hRatio₀,
      show ((3 : ℕ) : ℝ) * (-q / 3) = -q by norm_num; ring,
      Real.rpow_neg hRatio₀, Real.div_rpow hH.le hStar.le, inv_div]
  have hMean : (H₁ + H₁) / 2 = H₁ := by ring
  rw [firstHeightPrefactor, pairFactor, pairScale, hMean, hB, hEll, historyPrefactor, hRatio]
  unfold firstLabelWeight
  field_simp [(Real.rpow_pos_of_pos hε κ).ne', (Real.rpow_pos_of_pos hH q).ne',
    (Real.rpow_pos_of_pos hStar (3 * α)).ne', (Real.rpow_pos_of_pos (abs_pos.mpr hd) α).ne']

/-- The scalar prefactor is positive for positive radius and distinct
labels. -/
theorem historyPrefactor_pos {u r d q α : ℝ} (hr : 0 < r) (hd : d ≠ 0) :
    0 < historyPrefactor u r d q α :=
  div_pos (mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos hr _))
    (Real.rpow_pos_of_pos (abs_pos.mpr hd) _)

/-- The prefactor stays uniformly between positive constants on the
common radius and separation ranges. -/
theorem historyPrefactor_bounds {u r d q α r₀ R d₀ D : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hr₀ : 0 < r₀) (hr : r ∈ Icc r₀ R)
    (hd₀ : 0 < d₀) (hd : |d| ∈ Icc d₀ D) (hq : 0 ≤ q) (hα : 0 ≤ α) :
    Real.exp (-32) / (R ^ (q / 3) * D ^ α) ≤ historyPrefactor u r d q α ∧
      historyPrefactor u r d q α ≤ 1 / (r₀ ^ (q / 3) * d₀ ^ α) := by
  have hR := hr₀.trans_le (hr.1.trans hr.2)
  have hrPos := hr₀.trans_le hr.1
  have hdPos := hd₀.trans_le hd.1
  have hExp₀ : Real.exp (-32) ≤ Real.exp (-32 * (1 - u)) :=
    Real.exp_le_exp.mpr (by linarith only [hu.1])
  have hExp₁ : Real.exp (-32 * (1 - u)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by linarith only [hu.2])
  have hPow : 0 ≤ q / 3 := by positivity
  have hLower : r₀ ^ (q / 3) * d₀ ^ α ≤ r ^ (q / 3) * |d| ^ α :=
    mul_le_mul (Real.rpow_le_rpow hr₀.le hr.1 hPow) (Real.rpow_le_rpow hd₀.le hd.1 hα)
      (Real.rpow_nonneg hd₀.le _) (Real.rpow_nonneg hrPos.le _)
  have hUpper : r ^ (q / 3) * |d| ^ α ≤ R ^ (q / 3) * D ^ α :=
    mul_le_mul (Real.rpow_le_rpow hrPos.le hr.2 hPow) (Real.rpow_le_rpow hdPos.le hd.2 hα)
      (Real.rpow_nonneg hdPos.le _) (Real.rpow_nonneg hR.le _)
  rw [historyPrefactor, show -q / 3 = -(q / 3) by ring, Real.rpow_neg hrPos.le, ← div_eq_mul_inv, div_div]
  exact ⟨div_le_div₀ (Real.exp_nonneg _) hExp₀
      (mul_pos (Real.rpow_pos_of_pos hrPos _) (Real.rpow_pos_of_pos hdPos _)) hUpper,
    div_le_div₀ zero_le_one hExp₁
      (mul_pos (Real.rpow_pos_of_pos hr₀ _) (Real.rpow_pos_of_pos hd₀ _)) hLower⟩

/-- The scalar prefactor passes to the limit because the radius is
positive and the shorter-lift separation stays nonzero. -/
theorem tendsto_historyPrefactor {ι : Type*} {l : Filter ι} {u r d : ι → ℝ}
    {u₀ r₀ d₀ q α : ℝ} (hr₀ : 0 < r₀) (hd₀ : d₀ ≠ 0)
    (hu : Tendsto u l (𝓝 u₀)) (hr : Tendsto r l (𝓝 r₀)) (hd : Tendsto d l (𝓝 d₀)) :
    Tendsto (fun i => historyPrefactor (u i) (r i) (d i) q α) l
      (𝓝 (historyPrefactor u₀ r₀ d₀ q α)) := by
  have hArg : Tendsto (fun i => -32 * (1 - u i)) l (𝓝 (-32 * (1 - u₀))) :=
    (tendsto_const_nhds.sub hu).const_mul (-32 : ℝ)
  have hExp : Tendsto (fun i => Real.exp (-32 * (1 - u i))) l (𝓝 (Real.exp (-32 * (1 - u₀)))) :=
    Real.continuous_exp.continuousAt.tendsto.comp hArg
  have hR := hr.rpow_const (p := -q / 3) (Or.inl hr₀.ne')
  have hD := hd.abs.rpow_const (p := α) (Or.inl (abs_ne_zero.mpr hd₀))
  exact (hExp.mul hR).div hD (Real.rpow_pos_of_pos (abs_pos.mpr hd₀) α).ne'

/-- The common positive radius and separation bounds place the scalar
arguments on a compact set, giving locally uniform prefactor convergence. -/
theorem tendstoLocallyUniformly_historyPrefactor {u r : ℕ → ℝ → ℝ} {U R : ℝ → ℝ}
    {d : ℕ → ℝ} {D r₀ rMax d₀ dMax q α : ℝ}
    (hr₀ : 0 < r₀) (hd₀ : 0 < d₀) (hu : TendstoLocallyUniformly u U atTop)
    (hr : TendstoLocallyUniformly r R atTop) (hd : Tendsto d atTop (𝓝 D))
    (huBounds : ∀ n t, u n t ∈ Icc (0 : ℝ) 1) (hUBounds : ∀ t, U t ∈ Icc (0 : ℝ) 1)
    (hrBounds : ∀ n t, r n t ∈ Icc r₀ rMax) (hRBounds : ∀ t, R t ∈ Icc r₀ rMax)
    (hdBounds : ∀ n, |d n| ∈ Icc d₀ dMax) (hDBounds : |D| ∈ Icc d₀ dMax) :
    TendstoLocallyUniformly (fun n t => historyPrefactor (u n t) (r n t) (d n) q α)
      (fun t => historyPrefactor (U t) (R t) D q α) atTop := by
  let J := {x : ℝ | |x| ∈ Icc d₀ dMax}
  let K : Set (ℝ × (ℝ × ℝ)) := Icc 0 1 ×ˢ (Icc r₀ rMax ×ˢ J)
  have hJ : IsCompact J := isCompact_Icc.of_isClosed_subset (isClosed_Icc.preimage continuous_abs)
    (fun x hx => abs_le.mp (show |x| ≤ dMax from (show |x| ∈ Icc d₀ dMax from hx).2))
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_Icc.prod hJ)
  let F (p : ℝ × (ℝ × ℝ)) := historyPrefactor p.1 p.2.1 p.2.2 q α
  have hArg : Continuous (fun p : ℝ × (ℝ × ℝ) => -32 * (1 - p.1)) :=
    continuous_const.mul (continuous_const.sub continuous_fst)
  have hExp : Continuous (fun p : ℝ × (ℝ × ℝ) => Real.exp (-32 * (1 - p.1))) :=
    Real.continuous_exp.comp hArg
  have hRadius : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => p.2.1 ^ (-q / 3)) K :=
    (continuous_fst.comp continuous_snd).continuousOn.rpow_const (p := -q / 3) (fun p hp =>
      Or.inl (hr₀.trans_le hp.2.1.1).ne')
  have hSeparation : ContinuousOn (fun p : ℝ × (ℝ × ℝ) => |p.2.2| ^ α) K :=
    (continuous_abs.comp (continuous_snd.comp continuous_snd)).continuousOn.rpow_const (p := α)
      (fun p hp => Or.inl (hd₀.trans_le (show |p.2.2| ∈ Icc d₀ dMax from hp.2.2).1).ne')
  have hF : ContinuousOn F K := (hExp.continuousOn.mul hRadius).div hSeparation fun p hp =>
    (Real.rpow_pos_of_pos (hd₀.trans_le (show |p.2.2| ∈ Icc d₀ dMax from hp.2.2).1) α).ne'
  have hD : TendstoLocallyUniformly (fun n (_ : ℝ) => d n) (fun _ => D) atTop :=
    hd.tendstoUniformly_const.tendstoLocallyUniformly
  exact (hK.uniformContinuousOn_of_continuous hF).comp_tendstoLocallyUniformly
    (hu.prodMk (hr.prodMk hD)) (fun t => ⟨hUBounds t, hRBounds t, hDBounds⟩)
    (Eventually.of_forall fun n t => ⟨huBounds n t, hrBounds n t, hdBounds n⟩)

/-- The second spatial derivative of the limiting pair field retains
the two translated second derivatives and the scalar prefactor. -/
theorem shifted_pair_hasDerivAt {F F₁ F₂ : ℝ → ℝ} {W d y : ℝ}
    (hF : ∀ x, HasDerivAt F (F₁ x) x) (hF₁ : ∀ x, HasDerivAt F₁ (F₂ x) x) :
    HasDerivAt (fun x => W * (F x - F (x + d))) (W * (F₁ y - F₁ (y + d))) y ∧
    HasDerivAt (fun x => W * (F₁ x - F₁ (x + d))) (W * (F₂ y - F₂ (y + d))) y := by
  have hShift := (hasDerivAt_id' y).add_const d
  have hD : HasDerivAt (fun x => F (x + d)) (F₁ (y + d)) y := by
    simpa only [Function.comp_def, mul_one] using (hF (y + d)).comp y hShift
  have hD₁ : HasDerivAt (fun x => F₁ (x + d)) (F₂ (y + d)) y := by
    simpa only [Function.comp_def, mul_one] using (hF₁ (y + d)).comp y hShift
  exact ⟨((hF y).sub hD).const_mul W, ((hF₁ y).sub hD₁).const_mul W⟩

/-- The first-contact bound controls the translated pair via its local
radius and weight ratios. Both ratios approach one on a fixed label box. -/
theorem normalizedPair_abs_eq_pairModulus {X : Type*} [MetricSpace X]
    {H a : X → ℝ} {x y : X} {ε κ q α b m H₁ : ℝ}
    (hε : 0 < ε) (hb : 0 < b) (hH : 0 < H₁) (hx : 0 < H x) (hy : 0 < H y) (hxy : x ≠ y) :
    |firstHeightPrefactor ε κ q α (dist x y) b m H₁ * ((a x - a y) / b ^ κ)| =
      pairModulus ε κ q α m H a x y *
        (firstLabelWeight m H₁ / firstLabelWeight m (H x)) * (((H x + H y) / 2) / H₁) ^ q := by
  have hAvg := half_pos (add_pos hx hy)
  have hDist := dist_pos.mpr hxy
  have hMean : (H₁ + H₁) / 2 = H₁ := by ring
  have hScale : 0 < pairScale ε κ q α H₁ H₁ (dist x y) := by
    rw [pairScale, hMean]
    exact mul_pos (mul_pos (Real.rpow_pos_of_pos hε κ) (Real.rpow_pos_of_pos hH q))
      (Real.rpow_pos_of_pos hDist α)
  have hWeight (v : ℝ) : 0 < firstLabelWeight m v := Real.exp_pos _
  have hPref : 0 < firstHeightPrefactor ε κ q α (dist x y) b m H₁ :=
    mul_pos (div_pos (hWeight H₁) hScale) (Real.rpow_pos_of_pos hb κ)
  rw [abs_mul, abs_of_pos hPref, abs_div, abs_of_pos (Real.rpow_pos_of_pos hb κ),
    firstHeightPrefactor, pairFactor, pairModulus, pairScale, pairScale, hMean, Real.div_rpow hAvg.le hH.le]
  field_simp [(hWeight (H x)).ne', (Real.rpow_pos_of_pos hb κ).ne',
    (Real.rpow_pos_of_pos hε κ).ne', (Real.rpow_pos_of_pos hH q).ne',
    (Real.rpow_pos_of_pos hAvg q).ne', (Real.rpow_pos_of_pos hDist α).ne']

/-- Once the height and weight ratios tend to one, the first-contact
estimate passes to the pointwise bound on the limiting history. -/
theorem abs_limit_le_of_contact {X : Type*} [TopologicalSpace X] {S : Set X}
    {V : ℕ → X → ℝ} {v : X → ℝ} {B : ℕ → X → ℝ} {L : ℝ}
    (hV : TendstoLocallyUniformlyOn V v atTop S)
    (hFactor : ∀ x ∈ S, Tendsto (fun n => B n x) atTop (𝓝 1))
    (hContact : ∀ x ∈ S, ∀ᶠ n in atTop, |V n x| ≤ L * B n x) :
    ∀ x ∈ S, |v x| ≤ L := by
  intro x hx
  have hB : Tendsto (fun n => L * B n x) atTop (𝓝 L) := by
    simpa only [mul_one] using (hFactor x hx).const_mul L
  exact le_of_tendsto_of_tendsto (hV.tendsto_at hx).abs hB (hContact x hx)

/-- The limiting terminal value retains the attained contact level. -/
theorem abs_limit_eq_of_terminalContact {X : Type*} [TopologicalSpace X] {S : Set X}
    {V : ℕ → X → ℝ} {v : X → ℝ} {B : ℕ → ℝ} {L : ℝ} {x : X}
    (hV : TendstoLocallyUniformlyOn V v atTop S) (hx : x ∈ S)
    (hFactor : Tendsto B atTop (𝓝 1)) (hContact : ∀ᶠ n in atTop, |V n x| = L * B n) :
    |v x| = L := by
  have hB : Tendsto (fun n => L * B n) atTop (𝓝 L) := by
    simpa only [mul_one] using hFactor.const_mul L
  exact tendsto_nhds_unique (hV.tendsto_at hx).abs (hB.congr' (hContact.mono fun _ h => h.symm))

end

end DropFormation.Manuscript.AppE.Lemma01PairHistoryScale
