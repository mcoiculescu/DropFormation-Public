import DropFormation.Manuscript.AppF.Lemma05Suprema
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# The fixed-chart Hölder norm in the moving-window induction

A uniform stronger Hölder bound extends the lower-order difference
quotient continuously through the diagonal. Both suprema defining the
norm are then maxima of jointly continuous functions on fixed compact
sets.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.S05.Theorem02HolderNorm

open AppF.Lemma05Suprema

/-- The fixed closed unit chart used for the induction norm. -/
abbrev UnitChart := Icc (-1 : ℝ) 1

private def chartZero : UnitChart := ⟨0, by norm_num [UnitChart]⟩

local instance : Nonempty UnitChart := ⟨chartZero⟩

local instance : CompactSpace UnitChart :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- The difference quotient has value zero on the diagonal. -/
noncomputable def holderQuotient (σ : ℝ) (f : ℝ → ℝ) (x y : ℝ) : ℝ :=
  |f x - f y| / |x - y| ^ σ

@[simp] theorem holderQuotient_diag (σ : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    holderQuotient σ f x x = 0 := by simp [holderQuotient]

private noncomputable def valueSup (f : ℝ → ℝ) : ℝ :=
  sSup (range fun x : UnitChart => |f x.1|)

private noncomputable def pairSup (σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  sSup (range fun p : UnitChart × UnitChart => holderQuotient σ f p.1.1 p.2.1)

/-- The sum of the supremum norm and the Hölder seminorm on the chart. -/
noncomputable def holderNorm (σ : ℝ) (f : ℝ → ℝ) : ℝ :=
  valueSup f + pairSup σ f

private theorem sSup_range_nonneg {X : Type*} {g : X → ℝ} (x : X)
    (hx : 0 ≤ g x) : 0 ≤ sSup (range g) := by
  by_cases hb : BddAbove (range g)
  · exact hx.trans (le_csSup hb (mem_range_self x))
  · rw [Real.sSup_of_not_bddAbove hb]

private theorem valueSup_nonneg (f : ℝ → ℝ) : 0 ≤ valueSup f :=
  sSup_range_nonneg chartZero (abs_nonneg _)

private theorem pairSup_nonneg (σ : ℝ) (f : ℝ → ℝ) : 0 ≤ pairSup σ f :=
  sSup_range_nonneg (chartZero, chartZero) (by simp)

theorem holderNorm_nonneg (σ : ℝ) (f : ℝ → ℝ) : 0 ≤ holderNorm σ f :=
  add_nonneg (valueSup_nonneg f) (pairSup_nonneg σ f)

theorem abs_le_holderNorm {σ : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f UnitChart)
    {x : ℝ} (hx : x ∈ UnitChart) : |f x| ≤ holderNorm σ f := by
  have hc : Continuous (fun y : UnitChart => |f y.1|) :=
    hf.abs.comp_continuous continuous_subtype_val (fun y => y.2)
  have hsup : |f x| ≤ valueSup f :=
    le_csSup ((isCompact_range hc).bddAbove) (mem_range_self (⟨x, hx⟩ : UnitChart))
  exact hsup.trans (le_add_of_nonneg_right (pairSup_nonneg σ f))

private theorem holderQuotient_le_power {σ α K : ℝ} {f : ℝ → ℝ} {x y : ℝ}
    (h : |f x - f y| ≤ K * |x - y| ^ α) (hxy : x ≠ y) :
    holderQuotient σ f x y ≤ K * |x - y| ^ (α - σ) := by
  have hd : 0 < |x - y| := abs_pos.mpr (sub_ne_zero.mpr hxy)
  unfold holderQuotient
  calc
    _ ≤ (K * |x - y| ^ α) / |x - y| ^ σ :=
      div_le_div_of_nonneg_right h (Real.rpow_nonneg hd.le _)
    _ = _ := by rw [Real.rpow_sub hd, mul_div_assoc]

private theorem holderQuotient_le_power_of_lt {σ α K : ℝ} {f : ℝ → ℝ} {x y : ℝ}
    (hgap : σ < α) (h : |f x - f y| ≤ K * |x - y| ^ α) :
    holderQuotient σ f x y ≤ K * |x - y| ^ (α - σ) := by
  by_cases hxy : x = y
  · subst y
    simp [Real.zero_rpow (sub_pos.mpr hgap).ne']
  · exact holderQuotient_le_power h hxy

theorem abs_increment_le_holderNorm {σ α K : ℝ} {f : ℝ → ℝ} (hgap : σ < α)
    (hK : 0 ≤ K) (hMod : ∀ x ∈ UnitChart, ∀ y ∈ UnitChart,
      |f x - f y| ≤ K * |x - y| ^ α)
    {x y : ℝ} (hx : x ∈ UnitChart) (hy : y ∈ UnitChart) :
    |f x - f y| ≤ holderNorm σ f * |x - y| ^ σ := by
  by_cases hxy : x = y
  · subst y
    rw [sub_self, abs_zero]
    exact mul_nonneg (holderNorm_nonneg σ f) (Real.rpow_nonneg (abs_nonneg _) _)
  have hb : BddAbove (range fun p : UnitChart × UnitChart =>
      holderQuotient σ f p.1.1 p.2.1) := by
    refine ⟨K * (2 : ℝ) ^ (α - σ), ?_⟩
    rintro _ ⟨p, rfl⟩
    have hp : |(p.1 : ℝ) - (p.2 : ℝ)| ≤ 2 :=
      abs_le.mpr ⟨by linarith only [p.1.property.1, p.2.property.2],
        by linarith only [p.1.property.2, p.2.property.1]⟩
    exact (holderQuotient_le_power_of_lt hgap (hMod _ p.1.property _ p.2.property)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (abs_nonneg _) hp (sub_nonneg.mpr hgap.le)) hK)
  have hq : holderQuotient σ f x y ≤ pairSup σ f :=
    le_csSup hb (mem_range_self ((⟨x, hx⟩, ⟨y, hy⟩) : UnitChart × UnitChart))
  exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _)).mp
    (hq.trans (le_add_of_nonneg_left (valueSup_nonneg f)))

private theorem continuous_holderQuotient {T : Type*} [TopologicalSpace T]
    {F : T → ℝ → ℝ} {σ α K : ℝ} (hσ : 0 ≤ σ) (hgap : σ < α)
    (hF : Continuous (fun p : T × UnitChart => F p.1 p.2.1))
    (hMod : ∀ t x y, x ∈ UnitChart → y ∈ UnitChart →
      |F t x - F t y| ≤ K * |x - y| ^ α) :
    Continuous (fun p : T × (UnitChart × UnitChart) =>
      holderQuotient σ (F p.1) p.2.1.1 p.2.2.1) := by
  let P := T × (UnitChart × UnitChart)
  have h₁ : Continuous (fun p : P => F p.1 p.2.1.1) :=
    hF.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h₂ : Continuous (fun p : P => F p.1 p.2.2.1) :=
    hF.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hx : Continuous (fun p : P => (p.2.1 : ℝ)) :=
    continuous_subtype_val.comp (continuous_fst.comp continuous_snd)
  have hy : Continuous (fun p : P => (p.2.2 : ℝ)) :=
    continuous_subtype_val.comp (continuous_snd.comp continuous_snd)
  have hd : Continuous (fun p : P => |(p.2.1 : ℝ) - (p.2.2 : ℝ)|) := (hx.sub hy).abs
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x, y⟩
  by_cases hxy : x = y
  · subst y
    change Tendsto (fun p : P => holderQuotient σ (F p.1) p.2.1.1 p.2.2.1)
      (𝓝 (t, x, x)) (𝓝 (holderQuotient σ (F t) x.1 x.1))
    rw [holderQuotient_diag]
    apply squeeze_zero' (g := fun p : P => K * |(p.2.1 : ℝ) - (p.2.2 : ℝ)| ^ (α - σ))
    · exact Eventually.of_forall (fun p => div_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (abs_nonneg _) _))
    · exact Eventually.of_forall (fun p => holderQuotient_le_power_of_lt hgap
        (hMod p.1 p.2.1.1 p.2.2.1 p.2.1.2 p.2.2.2))
    · have hCont : ContinuousAt
          (fun p : P => K * |(p.2.1 : ℝ) - (p.2.2 : ℝ)| ^ (α - σ)) (t, x, x) :=
        (((Real.continuous_rpow_const (sub_nonneg.mpr hgap.le)).comp hd).const_mul K).continuousAt
      simpa only [ContinuousAt, sub_self, abs_zero, Real.zero_rpow (sub_pos.mpr hgap).ne',
        mul_zero] using hCont
  · have hxy' : (x : ℝ) ≠ (y : ℝ) := fun h => hxy (Subtype.ext h)
    have hpos := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy')) σ
    exact ((h₁.sub h₂).abs.continuousAt).div
      ((Real.continuous_rpow_const hσ).comp hd).continuousAt hpos.ne'

/-- A uniformly stronger Hölder increment bound makes the fixed-chart
norm continuous in the chart parameters. -/
theorem continuous_holderNorm {T : Type*} [TopologicalSpace T] {F : T → ℝ → ℝ}
    {σ α K : ℝ} (hσ : 0 ≤ σ) (hgap : σ < α)
    (hF : Continuous (fun p : T × UnitChart => F p.1 p.2.1))
    (hMod : ∀ t x y, x ∈ UnitChart → y ∈ UnitChart →
      |F t x - F t y| ≤ K * |x - y| ^ α) :
    Continuous (fun t => holderNorm σ (F t)) := by
  have hSup : Continuous (fun t => valueSup (F t)) :=
    continuous_sSup_range_of_compact (F := fun t (x : UnitChart) => |F t x.1|) hF.abs
  have hSem : Continuous (fun t => pairSup σ (F t)) :=
    continuous_sSup_range_of_compact
      (F := fun t (p : UnitChart × UnitChart) => holderQuotient σ (F t) p.1.1 p.2.1)
      (continuous_holderQuotient hσ hgap hF hMod)
  exact hSup.add hSem

private theorem valueSup_le {B : ℝ} {f : ℝ → ℝ}
    (hSup : ∀ x ∈ UnitChart, |f x| ≤ B) : valueSup f ≤ B := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨x, rfl⟩
  exact hSup x.1 x.2

private theorem pairSup_le {σ B : ℝ} {f : ℝ → ℝ}
    (hQ : ∀ x y, x ∈ UnitChart → y ∈ UnitChart → holderQuotient σ f x y ≤ B) :
    pairSup σ f ≤ B := by
  apply csSup_le (range_nonempty _)
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact hQ x.1 y.1 x.2 y.2

theorem holderNorm_le_of_bounds {σ B : ℝ} {f : ℝ → ℝ}
    (hB : 0 ≤ B) (hSup : ∀ x ∈ UnitChart, |f x| ≤ B)
    (hHolder : ∀ x ∈ UnitChart, ∀ y ∈ UnitChart,
      |f x - f y| ≤ B * |x - y| ^ σ) : holderNorm σ f ≤ 2 * B := by
  have hQ (x y : ℝ) (hx : x ∈ UnitChart) (hy : y ∈ UnitChart) :
      holderQuotient σ f x y ≤ B := by
    by_cases hxy : x = y
    · subst y
      simpa only [holderQuotient_diag] using hB
    · exact (div_le_iff₀ (Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hxy)) _)).2
        (hHolder x hx y hy)
  unfold holderNorm
  linarith only [valueSup_le hSup, pairSup_le hQ]

private theorem abs_sub_le_two {x y : ℝ} (hx : x ∈ UnitChart) (hy : y ∈ UnitChart) :
    |x - y| ≤ 2 :=
  abs_le.mpr ⟨by linarith [hx.1, hy.2], by linarith [hx.2, hy.1]⟩

/-- A function and its Lipschitz seminorm bounded by the same number
have fixed-chart Hölder norm bounded by three times that number. -/
theorem holderNorm_le_of_lipschitz {σ B : ℝ} {f : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hB : 0 ≤ B)
    (hSup : ∀ x ∈ UnitChart, |f x| ≤ B)
    (hLip : ∀ x y, x ∈ UnitChart → y ∈ UnitChart → |f x - f y| ≤ B * |x - y|) :
    holderNorm σ f ≤ 3 * B := by
  have hQ (x y : ℝ) (hx : x ∈ UnitChart) (hy : y ∈ UnitChart) :
      holderQuotient σ f x y ≤ 2 * B := by
    by_cases hxy : x = y
    · subst y
      rw [holderQuotient_diag]
      positivity
    · have hPow : |x - y| ^ (1 - σ) ≤ (2 : ℝ) := by
        calc
          _ ≤ (2 : ℝ) ^ (1 - σ) :=
            Real.rpow_le_rpow (abs_nonneg _) (abs_sub_le_two hx hy) (sub_nonneg.mpr hσ₁)
          _ ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (sub_le_self 1 hσ)
          _ = _ := Real.rpow_one _
      have hLip' : |f x - f y| ≤ B * |x - y| ^ (1 : ℝ) := by
        simpa only [Real.rpow_one] using hLip x y hx hy
      exact (holderQuotient_le_power hLip' hxy).trans
        (by simpa only [mul_comm B 2] using mul_le_mul_of_nonneg_left hPow hB)
  unfold holderNorm
  linarith only [valueSup_le hSup, pairSup_le hQ]

/-- The initial derivative bound through order eleven supplies the
Lipschitz estimate for each derivative in the induction norm. -/
theorem holderNorm_le_of_derivative {σ B : ℝ} {f f' : ℝ → ℝ}
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1) (hB : 0 ≤ B)
    (hSup : ∀ x ∈ UnitChart, |f x| ≤ B)
    (hFD : ∀ x ∈ UnitChart, HasDerivAt f (f' x) x)
    (hDeriv : ∀ x ∈ UnitChart, |f' x| ≤ B) : holderNorm σ f ≤ 3 * B := by
  apply holderNorm_le_of_lipschitz hσ hσ₁ hB hSup
  intro x y hx hy
  have h := (convex_Icc (-1 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => (hFD z hz).hasDerivWithinAt)
    (fun z hz => by simpa only [Real.norm_eq_abs] using hDeriv z hz) hy hx
  simpa only [Real.norm_eq_abs] using h

end DropFormation.Manuscript.S05.Theorem02HolderNorm
