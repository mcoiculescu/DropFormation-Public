import DropFormation.Manuscript.AppE.Lemma01PairFrameLimit
import DropFormation.Manuscript.AppE.Lemma01PairHistoryScale

/-!
# The limit of the weighted fixed-label increment

Local uniform convergence survives the moving signed separation and the
scalar prefactor. The same argument applies to the two spatial jets.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairWeightedProfileLimit

open Filter Set
open scoped Topology

/-- Products of locally uniformly convergent sequences with continuous
limits converge locally uniformly. -/
theorem tendstoLocallyUniformly_mul_of_continuous {X : Type*} [TopologicalSpace X] [LocallyCompactSpace X]
    {F G : ℕ → X → ℝ} {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hF : TendstoLocallyUniformly F f atTop) (hG : TendstoLocallyUniformly G g atTop) :
    TendstoLocallyUniformly (fun n x => F n x * G n x) (fun x => f x * g x) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  obtain ⟨A₀, hA⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  obtain ⟨B₀, hB⟩ := hK.exists_bound_of_continuousOn hg.continuousOn
  let A := max A₀ 0
  let B := max B₀ 0
  have hA₀ : 0 ≤ A := le_max_right _ _
  have hB₀ : 0 ≤ B := le_max_right _ _
  have hfu := (tendstoLocallyUniformly_iff_forall_isCompact.mp hF) K hK
  have hgu := (tendstoLocallyUniformly_iff_forall_isCompact.mp hG) K hK
  rw [Metric.tendstoUniformlyOn_iff] at hfu hgu ⊢
  intro ε hε
  let δ := ε / (2 * (A + B + 1))
  have hSum : 0 < A + B + 1 := by positivity
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hfu δ hδ, hgu δ hδ, hgu 1 zero_lt_one] with n hFn hGn hGn₁ x hx
  have hFδ : |f x - F n x| < δ := by simpa only [Real.dist_eq] using hFn x hx
  have hGδ : |g x - G n x| < δ := by simpa only [Real.dist_eq] using hGn x hx
  have hG₁ : |g x - G n x| < 1 := by simpa only [Real.dist_eq] using hGn₁ x hx
  have hfRaw : |f x| ≤ A₀ := by simpa only [Real.norm_eq_abs] using hA x hx
  have hgRaw : |g x| ≤ B₀ := by simpa only [Real.norm_eq_abs] using hB x hx
  have hfB : |f x| ≤ A := hfRaw.trans (le_max_left _ _)
  have hgB : |g x| ≤ B := hgRaw.trans (le_max_left _ _)
  have hGnB : |G n x| ≤ B + 1 := by
    have hQ := abs_add_le (g x) (G n x - g x)
    rw [show g x + (G n x - g x) = G n x by ring, abs_sub_comm (G n x) (g x)] at hQ
    linarith only [hQ, hgB, hG₁]
  rw [Real.dist_eq, show f x * g x - F n x * G n x =
    f x * (g x - G n x) + (f x - F n x) * G n x by ring]
  calc
    _ ≤ |f x * (g x - G n x)| + |(f x - F n x) * G n x| := abs_add_le _ _
    _ ≤ A * δ + δ * (B + 1) := by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_mul hfB hGδ.le (abs_nonneg _) hA₀)
        (mul_le_mul hFδ.le hGnB (abs_nonneg _) hδ.le)
    _ = δ * (A + B + 1) := by ring
    _ = ε / 2 := by
      dsimp only [δ]
      field_simp [hSum.ne']
    _ < ε := by linarith

/-- The same subsequence converges after taking the signed shifted
increment and multiplying by the first-label prefactor. -/
theorem tendstoLocallyUniformly_weighted_pairProfile
    {W : ℕ → ℝ → ℝ} {w : ℝ → ℝ} {F : ℕ → ℝ × ℝ → ℝ} {f : ℝ × ℝ → ℝ} {d : ℕ → ℝ} {D : ℝ}
    (hw : Continuous w) (hf : Continuous f) (hW : TendstoLocallyUniformly W w atTop)
    (hF : TendstoLocallyUniformly F f atTop) (hd : Tendsto d atTop (𝓝 D)) :
    TendstoLocallyUniformly (fun n (p : ℝ × ℝ) => W n p.1 * (F n p - F n (p.1, p.2 + d n)))
      (fun p => w p.1 * (f p - f (p.1, p.2 + D))) atTop := by
  have hShift : TendstoLocallyUniformly (fun n (p : ℝ × ℝ) => F n (p.1, p.2 + d n))
      (fun p => f (p.1, p.2 + D)) atTop := by
    rw [tendstoLocallyUniformly_iff_forall_isCompact]
    intro K hK
    apply Lemma01PairFrameLimit.tendstoUniformlyOn_historyProfile_inFrame hK
      (continuous_snd.continuousOn.fun_add continuousOn_const) hf _ hF
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(Metric.tendsto_nhds.mp hd) ε hε] with n hn p _
    simpa only [Real.dist_eq, add_sub_add_left_eq_sub, abs_sub_comm] using hn
  have hSub : UniformContinuous (fun p : ℝ × ℝ => p.1 - p.2) := uniformContinuous_sub
  have hDiff := hSub.comp_tendstoLocallyUniformly (hF.prodMk hShift)
  exact tendstoLocallyUniformly_mul_of_continuous (hw.comp continuous_fst)
    (hf.sub (hf.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))))
    (hW.comp _ continuous_fst) hDiff

end DropFormation.Manuscript.AppE.Lemma01PairWeightedProfileLimit
