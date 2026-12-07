import DropFormation.Manuscript.AppF.Lemma04ClosureBounds
import DropFormation.Manuscript.AppF.Lemma04LabelWeightTransfer

/-!
# Ordinary and natural label bounds for the closure and the remainder

The natural derivatives pull back exactly under the inverse volume map.
The order-four coefficient expansion then preserves the saturated
exponents of the Eulerian estimates.
-/

open Set
open scoped ContDiff

namespace DropFormation.Manuscript.AppF.Lemma04ClosureLabelBounds

open Lemma04ClosureBounds Lemma04NaturalPullback Lemma04LabelConversion
open Lemma04LabelExpansion Lemma04LabelWeightTransfer
open S05.Prop01JetIdentities S05.Prop01JetScale S05.Prop01WeightedEvaluation

/-- The constant when the ordinary and natural bounds are added. -/
noncomputable def summedConstant (K ν B : ℝ) : ℝ :=
  (1 + transferConstant * K ^ ν) * B

private theorem abs_ordinary_add_natural_le {h Z f : ℝ → ℝ} {U I : Set ℝ}
    (hU : IsOpen U) (hI : IsOpen I) (hMap : MapsTo Z I U)
    (hh : ContDiffOn ℝ 7 h U) (hZreg : ContDiffOn ℝ 4 Z I) (hf : ContDiffOn ℝ 4 f U)
    (hpos : ∀ z ∈ U, 0 < h z)
    (hZ : ∀ s ∈ I, HasDerivAt Z ((h (Z s) ^ (2 : ℕ))⁻¹) s)
    {s : ℝ} (hs : s ∈ I) {K w ν B : ℝ} (hK : 1 ≤ K) (hw : 0 ≤ w) (hSmall : K * w ≤ 1)
    (hν : 0 < ν) (hB : 0 ≤ B)
    (hGrade : jetScale ν 10 (fun k => jet h k (Z s)) ≤ K * w) {m : ℕ}
    (hNatural : ∀ i ≤ 4, |iterateD h i f (Z s)| ≤ B * w ^ (min ((m + i : ℕ) : ℝ) ν))
    {j : ℕ} (hj : j ≤ 4) :
    |ordinary (h ∘ Z) j (f ∘ Z) s| + |naturalPower (h ∘ Z) (f ∘ Z) j s| ≤
      summedConstant K ν B * w ^ (min ((m + j : ℕ) : ℝ) ν) := by
  have hh₄ : ContDiffOn ℝ 4 h U := hh.of_le (by norm_num)
  have hNat (i : ℕ) (hi : i ≤ j) :
      |naturalPower (h ∘ Z) (f ∘ Z) i s| ≤ B * w ^ (min ((m + i : ℕ) : ℝ) ν) := by
    have hEq := naturalPower_comp_eqOn hU hI (hi.trans hj) hh₄ hf hMap
      (fun z hz => (hpos z hz).ne') hZ
    rw [hEq hs]
    exact hNatural i (hi.trans hj)
  have hJet (k : ℕ) (hk : 1 ≤ k) (hkj : k ≤ j + 1) :
      |pulledJet h Z k s| ≤ (K * w) ^ (min (k : ℝ) ν) :=
    (abs_jet_le hν (k := 10) (a := fun i => jet h i (Z s)) hk (by omega)).trans
      (Real.rpow_le_rpow (jetScale_nonneg ν 10 _) hGrade (le_min (Nat.cast_nonneg _) hν.le))
  have hHj : ContDiffOn ℝ j (h ∘ Z) I :=
    (hh₄.comp hZreg hMap).of_le (by exact_mod_cast hj)
  have hfj : ContDiffOn ℝ j (f ∘ Z) I :=
    (hf.comp hZreg hMap).of_le (by exact_mod_cast hj)
  have hOrd := abs_ordinary_le_of_natural (Z := Z) (h := h) (f := f ∘ Z) (m := m)
    hI hj hHj hfj (fun u hu => (hpos (Z u) (hMap hu)).ne')
    (fun u hu => by simpa only [iteratedDeriv_zero] using
      differentiableAt_heightJet hU hh (hMap hu) (k := 0) (by norm_num))
    (fun u hu k _ hk => differentiableAt_heightJet hU hh (hMap hu) (by omega))
    hZ hs hK hw hSmall hν.le hB hJet hNat
  calc
    _ ≤ transferConstant * B * K ^ ν * w ^ (min ((m + j : ℕ) : ℝ) ν) +
        B * w ^ (min ((m + j : ℕ) : ℝ) ν) := add_le_add hOrd (hNat j le_rfl)
    _ = summedConstant K ν B * w ^ (min ((m + j : ℕ) : ℝ) ν) := by
      unfold summedConstant
      ring

/-- The two pointwise summed bounds, using the actual `E/h` and `R/h`. -/
theorem label_closure_and_remainder_bounds {h W E Z : ℝ → ℝ} {T μ ν K F C s : ℝ}
    {U I : Set ℝ} (hU : IsOpen U) (hI : IsOpen I) (hMap : MapsTo Z I U)
    (hh : ContDiffOn ℝ 7 h U) (hZreg : ContDiffOn ℝ 4 Z I)
    (hpos : ∀ z ∈ U, 0 < h z)
    (hZ : ∀ u ∈ I, HasDerivAt Z ((h (Z u) ^ (2 : ℕ))⁻¹) u)
    (hs : s ∈ I) (hμ : 0 < μ) (hν : 0 < ν) (hC : 0 ≤ C)
    (hR : ContDiffOn ℝ 4 (normalizedRemainder h E T) U)
    (env : ClosureJetEnvelope h W T μ ν K F (Z s))
    (input : RemainderPointwise h E T μ ν C (Z s)) {j : ℕ} (hj : j ≤ 4) :
    let H := h ∘ Z
    let r := (normalizedRemainder h E T) ∘ Z
    let e := (normalizedClosure h E) ∘ Z
    |ordinary H j r s| + |naturalPower H r j s| ≤
      summedConstant K ν (remainderConstant C F K μ ν) *
        (W (Z s)) ^ (min ((4 + j : ℕ) : ℝ) ν) ∧
    |ordinary H j e s| + |naturalPower H e j s| ≤
      summedConstant K ν (closureConstant C F K μ ν) *
        (W (Z s)) ^ (min ((2 + j : ℕ) : ℝ) ν) := by
  have hz : Z s ∈ U := hMap hs
  have h0 := hpos (Z s) hz
  have hCenter : Z s ∈ Icc (Z s - h (Z s)) (Z s + h (Z s)) :=
    ⟨sub_le_self _ h0.le, le_add_of_nonneg_right h0.le⟩
  have hGrade := env.local_jets (Z s) hCenter
  have hK₀ : 0 ≤ K := zero_le_one.trans env.scale
  have hCR := remainderConstant_nonneg (ν := ν) hC env.force_nonneg hK₀ hμ.le
  have hCE : 0 ≤ closureConstant C F K μ ν :=
    add_nonneg (mul_nonneg (mul_nonneg quadraticConstant_pos.le env.force_nonneg)
      (Real.rpow_nonneg hK₀ _)) hCR
  have hQuad := contDiffOn_normalizedQuadratic hU hh (fun z hz' => (hpos z hz').ne') T
  have hE : ContDiffOn ℝ 4 (normalizedClosure h E) U := by
    rw [normalizedClosure_eq_add h E T]
    exact hQuad.add hR
  constructor
  · apply abs_ordinary_add_natural_le (m := 4) hU hI hMap hh hZreg hR hpos hZ hs env.scale
      (env.nonneg (Z s)) env.small hν hCR hGrade _ hj
    intro i hi
    exact abs_iterateD_remainder_le h0.le hμ.le hν.le hC env input hi
  · apply abs_ordinary_add_natural_le (m := 2) hU hI hMap hh hZreg hE hpos hZ hs env.scale
      (env.nonneg (Z s)) env.small hν hCE hGrade _ hj
    intro i hi
    exact abs_iterateD_closure_le hU hz hh hpos hμ.le hν hC hR env input hi

end DropFormation.Manuscript.AppF.Lemma04ClosureLabelBounds
