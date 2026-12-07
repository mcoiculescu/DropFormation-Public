import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue

/-!
# The weighted pair quotient and first contact in Lemma E.1

Joint continuity through the diagonal follows from the spatial Lipschitz
estimate and the strict inequality `α < 1`. The minimum of the time coordinate
on a compact superlevel set gives an ordered pair at the first contact time.
-/

namespace DropFormation.Manuscript.AppE.Lemma01PairQuotient

open Filter Set
open scoped Topology

noncomputable section

variable {X : Type*} [MetricSpace X]

/-- The increment divided by the distance to power `α`, with value zero on the diagonal. -/
def distanceQuotient (α : ℝ) (a : X → ℝ) (x y : X) : ℝ :=
  |a x - a y| / dist x y ^ α

@[simp] theorem distanceQuotient_diagonal (α : ℝ) (a : X → ℝ) (x : X) :
    distanceQuotient α a x x = 0 := by simp [distanceQuotient]

theorem distanceQuotient_le {α K : ℝ} {a : X → ℝ} (x y : X)
    (h : |a x - a y| ≤ K * dist x y) (hα : α < 1) :
    distanceQuotient α a x y ≤ K * dist x y ^ (1 - α) := by
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow (sub_pos.mpr hα).ne']
  · have hd := dist_pos.mpr hxy
    rw [distanceQuotient, Real.rpow_sub hd, Real.rpow_one, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h (Real.rpow_nonneg hd.le _)

theorem continuousOn_distanceQuotient {ι : Type*} [TopologicalSpace ι]
    {I : Set ι} {a : ι → X → ℝ} {α K : ℝ} (hα : 0 < α) (hα' : α < 1)
    (ha : ContinuousOn (fun p : ι × X => a p.1 p.2) (I ×ˢ univ))
    (hLip : ∀ t ∈ I, ∀ x y, |a t x - a t y| ≤ K * dist x y) :
    ContinuousOn (fun p : ι × (X × X) => distanceQuotient α (a p.1) p.2.1 p.2.2)
      (I ×ˢ univ) := by
  have h₁ : ContinuousOn (fun p : ι × (X × X) => a p.1 p.2.1) (I ×ˢ univ) :=
    ha.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have h₂ : ContinuousOn (fun p : ι × (X × X) => a p.1 p.2.2) (I ×ˢ univ) :=
    ha.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hd : Continuous (fun p : ι × (X × X) => dist p.2.1 p.2.2) :=
    (continuous_fst.comp continuous_snd).dist (continuous_snd.comp continuous_snd)
  intro p hp
  rcases p with ⟨t, x, y⟩
  by_cases hxy : x = y
  · subst y
    change Tendsto (fun p : ι × (X × X) => distanceQuotient α (a p.1) p.2.1 p.2.2)
      (𝓝[I ×ˢ univ] (t, x, x)) (𝓝 (distanceQuotient α (a t) x x))
    rw [distanceQuotient_diagonal]
    apply squeeze_zero' (g := fun p => K * dist p.2.1 p.2.2 ^ (1 - α))
    · exact Eventually.of_forall fun p => div_nonneg (abs_nonneg _)
        (Real.rpow_nonneg dist_nonneg _)
    · have hNear : ∀ᶠ q : ι × (X × X) in 𝓝[I ×ˢ univ] (t, x, x),
          q ∈ I ×ˢ univ := self_mem_nhdsWithin
      exact hNear.mono fun p hp =>
        distanceQuotient_le p.2.1 p.2.2 (hLip p.1 hp.1 _ _) hα'
    · have hMajorant : ContinuousAt (fun p : ι × (X × X) => K * dist p.2.1 p.2.2 ^ (1 - α))
          (t, x, x) :=
        (((Real.continuous_rpow_const (sub_nonneg.mpr hα'.le)).comp hd).const_mul K).continuousAt
      simpa only [ContinuousWithinAt, dist_self, Real.zero_rpow (sub_pos.mpr hα').ne', mul_zero]
        using hMajorant.continuousWithinAt (s := (I ×ˢ univ : Set (ι × (X × X))))
  · exact ((h₁.sub h₂).abs (t, x, y) hp).div
      (((Real.continuous_rpow_const hα.le).comp hd).continuousWithinAt)
      (Real.rpow_pos_of_pos (dist_pos.mpr hxy) _).ne'

/-- The numerator weight at the first label in Lemma E.1. -/
def firstLabelWeight (m H : ℝ) : ℝ := Real.exp (-32 * (1 - m / H))

/-- The denominator `N₁₂` in Lemma E.1. -/
def pairScale (ε κ q α H₁ H₂ ell : ℝ) : ℝ :=
  ε ^ κ * ((H₁ + H₂) / 2) ^ q * ell ^ α

/-- The weighted quotient maximized over ordered pairs in the proof of Lemma E.1. -/
def pairModulus (ε κ q α m : ℝ) (H a : X → ℝ) (x y : X) : ℝ :=
  firstLabelWeight m (H x) * |a x - a y| / pairScale ε κ q α (H x) (H y) (dist x y)

@[simp] theorem pairModulus_diagonal (ε κ q α m : ℝ) (H a : X → ℝ) (x : X) :
    pairModulus ε κ q α m H a x x = 0 := by simp [pairModulus]

theorem continuousOn_pairModulus {ι : Type*} [TopologicalSpace ι]
    {I : Set ι} {H a : ι → X → ℝ} {m : ι → ℝ} {ε κ q α K : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hα' : α < 1)
    (hH : ContinuousOn (fun p : ι × X => H p.1 p.2) (I ×ˢ univ))
    (hHp : ∀ t ∈ I, ∀ x, 0 < H t x) (hm : ContinuousOn m I)
    (ha : ContinuousOn (fun p : ι × X => a p.1 p.2) (I ×ˢ univ))
    (hLip : ∀ t ∈ I, ∀ x y, |a t x - a t y| ≤ K * dist x y) :
    ContinuousOn (fun p : ι × (X × X) => pairModulus ε κ q α (m p.1) (H p.1) (a p.1) p.2.1 p.2.2)
      (I ×ˢ univ) := by
  have h₁ : ContinuousOn (fun p : ι × (X × X) => H p.1 p.2.1) (I ×ˢ univ) :=
    hH.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have h₂ : ContinuousOn (fun p : ι × (X × X) => H p.1 p.2.2) (I ×ˢ univ) :=
    hH.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      (fun _ hp => ⟨hp.1, mem_univ _⟩)
  have hm' : ContinuousOn (fun p : ι × (X × X) => m p.1) (I ×ˢ univ) :=
    hm.comp continuous_fst.continuousOn (fun _ hp => hp.1)
  have hW : ContinuousOn
      (fun p : ι × (X × X) => firstLabelWeight (m p.1) (H p.1 p.2.1)) (I ×ˢ univ) := by
    unfold firstLabelWeight
    have hArg : ContinuousOn (fun p : ι × (X × X) => -32 * (1 - m p.1 / H p.1 p.2.1)) (I ×ˢ univ) :=
      continuousOn_const.mul (continuousOn_const.sub (hm'.div h₁
        (fun p hp => (hHp p.1 hp.1 p.2.1).ne')))
    exact Real.continuous_exp.comp_continuousOn hArg
  have hAvg (p : ι × (X × X)) (hp : p ∈ I ×ˢ (univ : Set (X × X))) :
      0 < (H p.1 p.2.1 + H p.1 p.2.2) / 2 := by
    exact half_pos (add_pos (hHp p.1 hp.1 _) (hHp p.1 hp.1 _))
  have hPow := ((h₁.add h₂).div_const 2).rpow_const (p := q)
    (fun p hp => Or.inl (hAvg p hp).ne')
  have hFactor := hW.div (continuousOn_const.mul hPow) (fun p hp =>
    (mul_pos (Real.rpow_pos_of_pos hε κ) (Real.rpow_pos_of_pos (hAvg p hp) q)).ne')
  refine (hFactor.mul (continuousOn_distanceQuotient hα hα' ha hLip)).congr ?_
  intro p _
  simp only [pairModulus, pairScale, Pi.mul_apply, Pi.div_apply, Pi.add_apply, distanceQuotient]
  rw [div_mul_div_comm]

/-- A first contact with a constant level occurs at a fixed maximizing spatial point. -/
theorem exists_firstContact {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {f : ℝ → Y → ℝ} {t₀ t₁ L : ℝ}
    (hf : ContinuousOn (fun p : ℝ × Y => f p.1 p.2) (Icc t₀ t₁ ×ˢ univ))
    (hStart : ∀ y, f t₀ y < L) (hHit : ∃ t ∈ Icc t₀ t₁, ∃ y, L ≤ f t y) :
    ∃ t ∈ Ioc t₀ t₁, ∃ y, f t y = L ∧ (∀ u ∈ Ico t₀ t, ∀ z, f u z < L) ∧
      (∀ z, f t z ≤ L) := by
  let S : Set (ℝ × Y) := Icc t₀ t₁ ×ˢ univ
  let C : Set (ℝ × Y) := S ∩ (fun p : ℝ × Y => f p.1 p.2) ⁻¹' Ici L
  have hClosed : IsClosed C := hf.preimage_isClosed_of_isClosed
    (isClosed_Icc.prod isClosed_univ) isClosed_Ici
  have hCompact : IsCompact C := (isCompact_Icc.prod isCompact_univ).of_isClosed_subset
    hClosed inter_subset_left
  have hn : C.Nonempty := by
    obtain ⟨t, ht, y, hy⟩ := hHit
    exact ⟨(t, y), ⟨ht, mem_univ _⟩, hy⟩
  obtain ⟨p, hp, hMin⟩ := hCompact.exists_isMinOn hn continuous_fst.continuousOn
  have ht : t₀ < p.1 := lt_of_le_of_ne hp.1.1.1 (fun hEq =>
    (not_le_of_gt (hStart p.2)) (hEq ▸ hp.2))
  have hBefore (u : ℝ) (hu : u ∈ Ico t₀ p.1) (z : Y) : f u z < L := by
    by_contra! hc
    exact (not_le_of_gt hu.2) (hMin (show (u, z) ∈ C from
      ⟨⟨⟨hu.1, hu.2.le.trans hp.1.1.2⟩, mem_univ _⟩, hc⟩))
  have hAt (z : Y) : f p.1 z ≤ L := by
    by_contra! hz
    have hc : ContinuousOn (fun t => f t z) (Icc t₀ p.1) :=
      hf.comp (continuous_id.prodMk continuous_const).continuousOn
        (fun _ ht' => ⟨⟨ht'.1, ht'.2.trans hp.1.1.2⟩, mem_univ _⟩)
    obtain ⟨u, hu, huEq⟩ := intermediate_value_Icc ht.le hc
      (show L ∈ Icc (f t₀ z) (f p.1 z) from ⟨(hStart z).le, hz.le⟩)
    have hUp : u < p.1 := lt_of_le_of_ne hu.2 (fun hEq =>
      (ne_of_gt hz) (hEq ▸ huEq))
    exact (ne_of_lt (hBefore u ⟨hu.1, hUp⟩ z)) huEq
  exact ⟨p.1, ⟨ht, hp.1.1.2⟩, p.2, le_antisymm (hAt p.2) hp.2, hBefore, hAt⟩

/-- A fixed pair attaining the first contact has a nonnegative left derivative. -/
theorem derivative_nonneg_at_firstContact {f : ℝ → ℝ} {t₀ t d : ℝ}
    (ht : t₀ < t) (hMax : ∀ u ∈ Icc t₀ t, f u ≤ f t)
    (hDeriv : HasDerivWithinAt f d (Icc t₀ t) t) : 0 ≤ d := by
  have hCone : t₀ - t ∈ posTangentConeAt (Icc t₀ t) t :=
    sub_mem_posTangentConeAt_of_segment_subset (by rw [segment_symm, segment_eq_Icc ht.le])
  have hm : IsMaxOn f (Icc t₀ t) t := hMax
  have hs : (t₀ - t) * d ≤ 0 := by
    simpa only [ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
      using hm.localize.hasFDerivWithinAt_nonpos hDeriv.hasFDerivWithinAt hCone
  by_contra! hd
  exact (not_lt_of_ge hs) (mul_pos_of_neg_of_neg (sub_neg.mpr ht) hd)

end

end DropFormation.Manuscript.AppE.Lemma01PairQuotient
