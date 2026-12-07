import DropFormation.Manuscript.S04.Prop02Volterra
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.ProjIcc

/-!
# Proposition 4.2, transport characteristics

The characteristic equation in a signed exponential coordinate has a bounded,
uniformly Lipschitz vector field on every compact time interval. The original
equation is recovered by exponentiation, including the stationary zero label.
-/

open Set
open scoped NNReal Topology

noncomputable section

namespace DropFormation.Manuscript.S04.Prop02FlowODE

open Similarity Prop02Volterra

/-- The signed-label transport velocity from the similarity-coordinate equation. -/
def transportVelocity (δ : ℝ) (hδ : 2 < δ) (p : ℝ → ℝ) (t x : ℝ) : ℝ :=
  (responseRate δ + p t * (1 + responseModulation δ hδ x)) * x

private def logVelocity (δ : ℝ) (hδ : 2 < δ) (p : ℝ → ℝ) (c t z : ℝ) : ℝ :=
  responseRate δ + p t * (1 + responseModulation δ hδ (c * Real.exp z))

private theorem modulation_differentiable (δ : ℝ) (hδ : 2 < δ) :
    Differentiable ℝ (responseModulation δ hδ) := by
  intro x
  have hf := (analyticAt_profile δ hδ x).differentiableAt
  have hden : profile δ hδ x + (2 * δ - 1) ≠ 0 := by
    linarith [one_le_profile δ hδ x]
  exact ((hf.sub_const 1).const_mul (δ - 1)).div (hf.add_const (2 * δ - 1)) hden

private theorem abs_one_add_modulation_le (δ : ℝ) (hδ : 2 < δ) (x : ℝ) :
    |1 + responseModulation δ hδ x| ≤ δ := by
  have hδ' : 0 ≤ δ - 1 := by linarith
  have h := (responseModulation_le_cap δ hδ x).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hδ')
  rw [abs_of_nonneg (by linarith [responseModulation_nonneg δ hδ x])]
  linarith

private theorem logVelocity_lipschitz
    {δ : ℝ} (hδ : 2 < δ) (p : ℝ → ℝ) (c t : ℝ) (P : ℝ≥0) (hp : |p t| ≤ P) :
    LipschitzWith (P * ⟨3 * (δ - 1), by linarith⟩) (logVelocity δ hδ p c t) := by
  let b := responseModulation δ hδ
  have hder (z : ℝ) : HasDerivAt (logVelocity δ hδ p c t)
      (p t * (c * Real.exp z * deriv b (c * Real.exp z))) z := by
    have hexp := (Real.hasDerivAt_exp z).const_mul c
    have hb := (modulation_differentiable δ hδ (c * Real.exp z)).hasDerivAt.comp z hexp
    refine (((hb.const_add 1).const_mul (p t)).const_add (responseRate δ)).congr_deriv ?_
    ring
  apply lipschitzWith_of_nnnorm_deriv_le (fun z => (hder z).differentiableAt)
  intro z
  change ‖deriv (logVelocity δ hδ p c t) z‖ ≤ (P : ℝ) * (3 * (δ - 1))
  rw [(hder z).deriv, Real.norm_eq_abs, abs_mul]
  have hδ' : 0 ≤ 3 * (δ - 1) := by linarith
  have h := (responseModulation_and_deriv_bound δ hδ (c * Real.exp z)).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hδ')
  exact mul_le_mul hp (by dsimp [b]; linarith [abs_nonneg (b (c * Real.exp z))])
    (abs_nonneg _) P.coe_nonneg

/-- The velocity is uniformly Lipschitz in the label when the tension is bounded. -/
theorem transportVelocity_lipschitz
    {δ : ℝ} (hδ : 2 < δ) (p : ℝ → ℝ) (t : ℝ) (P : ℝ≥0) (hp : |p t| ≤ P) :
    LipschitzWith
      (⟨responseRate δ, (responseRate_pos hδ).le⟩ + P * ⟨1 + 3 * (δ - 1), by linarith⟩)
      (transportVelocity δ hδ p t) := by
  let b := responseModulation δ hδ
  have hder (z : ℝ) : HasDerivAt (transportVelocity δ hδ p t)
      (responseRate δ + p t * (1 + b z + z * deriv b z)) z := by
    have hb := (modulation_differentiable δ hδ z).hasDerivAt
    have hcoef := ((hb.const_add 1).const_mul (p t)).const_add (responseRate δ)
    refine (hcoef.mul (hasDerivAt_id z)).congr_deriv ?_
    simp only [id_eq, mul_one]
    ring
  apply lipschitzWith_of_nnnorm_deriv_le (fun z => (hder z).differentiableAt)
  intro z
  change ‖deriv (transportVelocity δ hδ p t) z‖ ≤ responseRate δ + (P : ℝ) * (1 + 3 * (δ - 1))
  rw [(hder z).deriv, Real.norm_eq_abs]
  have hδ' : 0 ≤ 3 * (δ - 1) := by linarith
  have h := (responseModulation_and_deriv_bound δ hδ z).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) hδ')
  calc
    _ ≤ |responseRate δ| + |p t * (1 + b z + z * deriv b z)| := abs_add_le _ _
    _ = responseRate δ + |p t| * |1 + b z + z * deriv b z| := by
      rw [abs_of_nonneg (responseRate_pos hδ).le, abs_mul]
    _ ≤ _ := by
      gcongr
      calc
        _ ≤ |1 + b z| + |z * deriv b z| := abs_add_le _ _
        _ ≤ 1 + |b z| + |z * deriv b z| := by
          simpa only [abs_one] using add_le_add (abs_add_le (1 : ℝ) (b z))
            (le_refl |z * deriv b z|)
        _ ≤ _ := by dsimp [b] at *; linarith

private theorem exists_tension_bound {p : ℝ → ℝ} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) (hp : ContinuousOn p (Icc a b)) :
    ∃ P : ℝ≥0, ∀ t ∈ Icc a b, |p t| ≤ P := by
  obtain ⟨t, _, ht⟩ := isCompact_Icc.exists_isMaxOn ⟨t₀, ht₀⟩ hp.abs
  exact ⟨⟨|p t|, abs_nonneg _⟩, fun r hr => ht hr⟩

/-- A characteristic through any prescribed time and label on a compact time interval. -/
theorem exists_transportCharacteristicOn
    {δ a b t₀ : ℝ} (hδ : 2 < δ) (ht₀ : t₀ ∈ Icc a b) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, x t₀ = x₀ ∧ ∀ t ∈ Icc a b,
      HasDerivWithinAt x (transportVelocity δ hδ p t (x t)) (Icc a b) t := by
  obtain ⟨P, hP⟩ := exists_tension_bound ht₀ hp
  let z₀ := Real.log |x₀|
  let c := x₀ / Real.exp z₀
  let L : ℝ≥0 := ⟨responseRate δ + (P : ℝ) * δ,
    add_nonneg (responseRate_pos hδ).le (mul_nonneg P.coe_nonneg (by linarith))⟩
  let R : ℝ≥0 := ⟨(L : ℝ) * max (b - t₀) (t₀ - a),
    mul_nonneg L.coe_nonneg ((sub_nonneg.mpr ht₀.2).trans (le_max_left _ _))⟩
  have hPicard :
      IsPicardLindelof (logVelocity δ hδ p c) (⟨t₀, ht₀⟩ : Icc a b) z₀ R 0
        L (P * ⟨3 * (δ - 1), by linarith⟩) := by
    constructor
    · intro t ht
      exact (logVelocity_lipschitz hδ p c t P (hP t ht)).lipschitzOnWith
    · intro z _
      exact (hp.mul_const _).const_add _
    · intro t ht z _
      change ‖responseRate δ + p t * (1 + responseModulation δ hδ (c * Real.exp z))‖ ≤
        responseRate δ + (P : ℝ) * δ
      rw [Real.norm_eq_abs]
      calc
        _ ≤ |responseRate δ| + |p t * (1 + responseModulation δ hδ (c * Real.exp z))| :=
          abs_add_le _ _
        _ = responseRate δ + |p t| * |1 + responseModulation δ hδ (c * Real.exp z)| := by
          rw [abs_of_nonneg (responseRate_pos hδ).le, abs_mul]
        _ ≤ _ := add_le_add le_rfl
          (mul_le_mul (hP t ht) (abs_one_add_modulation_le δ hδ _) (abs_nonneg _) P.coe_nonneg)
    · change (L : ℝ) * max (b - t₀) (t₀ - a) ≤ (L : ℝ) * max (b - t₀) (t₀ - a) - 0
      exact le_of_eq (sub_zero _).symm
  obtain ⟨z, hz₀, hz⟩ := hPicard.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨fun t => c * Real.exp (z t), ?_, fun t ht => ?_⟩
  · change c * Real.exp (z t₀) = x₀
    rw [show z t₀ = z₀ from hz₀]
    exact div_mul_cancel₀ _ (Real.exp_pos z₀).ne'
  · refine ((hz t ht).exp.const_mul c).congr_deriv ?_
    unfold transportVelocity logVelocity
    ring


/-- Two characteristics through the same time and label agree on their common interval. -/
theorem transportCharacteristicOn_eqOn
    {δ a b t₀ : ℝ} (hδ : 2 < δ) (ht₀ : t₀ ∈ Icc a b) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) {x y : ℝ → ℝ}
    (hx : ∀ t ∈ Icc a b, HasDerivWithinAt x (transportVelocity δ hδ p t (x t)) (Icc a b) t)
    (hy : ∀ t ∈ Icc a b, HasDerivWithinAt y (transportVelocity δ hδ p t (y t)) (Icc a b) t)
    (hxy : x t₀ = y t₀) : EqOn x y (Icc a b) := by
  obtain ⟨P, hP⟩ := exists_tension_bound ht₀ hp
  have hLip (t : ℝ) (ht : t ∈ Icc a b) :=
    (transportVelocity_lipschitz hδ p t P (hP t ht)).lipschitzOnWith (s := (univ : Set ℝ))
  have hLeft (t : ℝ) (ht : t ∈ Ioc a t₀) : Icc a b ∈ 𝓝[Iic t] t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds ht.1)] with r hr₁ hr₂
    exact ⟨hr₂, hr₁.trans (ht.2.trans ht₀.2)⟩
  have hRight (t : ℝ) (ht : t ∈ Ico t₀ b) : Icc a b ∈ 𝓝[Ici t] t := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds ht.2)] with r hr₁ hr₂
    exact ⟨(ht₀.1.trans ht.1).trans hr₁, hr₂⟩
  have hLs : Icc a t₀ ⊆ Icc a b := Icc_subset_Icc_right ht₀.2
  have hRs : Icc t₀ b ⊆ Icc a b := Icc_subset_Icc_left ht₀.1
  have hLi : Ioc a t₀ ⊆ Icc a b := Ioc_subset_Icc_self.trans hLs
  have hRi : Ico t₀ b ⊆ Icc a b := Ico_subset_Icc_self.trans hRs
  have hxC := HasDerivWithinAt.continuousOn hx
  have hyC := HasDerivWithinAt.continuousOn hy
  have hL : EqOn x y (Icc a t₀) :=
    ODE_solution_unique_of_mem_Icc_left (fun t ht => hLip t (hLi ht))
      (hxC.mono hLs) (fun t ht => (hx t (hLi ht)).mono_of_mem_nhdsWithin (hLeft t ht))
      (fun _ _ => mem_univ _) (hyC.mono hLs)
      (fun t ht => (hy t (hLi ht)).mono_of_mem_nhdsWithin (hLeft t ht)) (fun _ _ => mem_univ _) hxy
  have hR : EqOn x y (Icc t₀ b) :=
    ODE_solution_unique_of_mem_Icc_right (fun t ht => hLip t (hRi ht))
      (hxC.mono hRs) (fun t ht => (hx t (hRi ht)).mono_of_mem_nhdsWithin (hRight t ht))
      (fun _ _ => mem_univ _) (hyC.mono hRs)
      (fun t ht => (hy t (hRi ht)).mono_of_mem_nhdsWithin (hRight t ht)) (fun _ _ => mem_univ _) hxy
  intro t ht
  rcases le_total t t₀ with ht' | ht'
  · exact hL ⟨ht.1, ht'⟩
  · exact hR ⟨ht', ht.2⟩

/-- For continuous tension on the real line the characteristic can be chosen
globally continuous and differentiable at every point of the target interval. -/
theorem exists_transportCharacteristic
    {δ a b t₀ : ℝ} (hδ : 2 < δ) (ht₀ : t₀ ∈ Icc a b) {p : ℝ → ℝ}
    (hp : Continuous p) (x₀ : ℝ) :
    ∃ x : ℝ → ℝ, Continuous x ∧ x t₀ = x₀ ∧ ∀ t ∈ Icc a b,
      HasDerivAt x (transportVelocity δ hδ p t (x t)) t := by
  let s := Icc (a - 1) (b + 1)
  have hab : a - 1 ≤ b + 1 := by linarith [ht₀.1, ht₀.2]
  have hmem (t : ℝ) (ht : t ∈ Icc a b) : t ∈ s := by
    change a - 1 ≤ t ∧ t ≤ b + 1
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨x, hx₀, hx⟩ := exists_transportCharacteristicOn hδ (hmem t₀ ht₀) hp.continuousOn x₀
  let clip := projIcc (a - 1) (b + 1) hab
  let y (t : ℝ) := x (clip t)
  have hxy (t : ℝ) (ht : t ∈ s) : y t = x t := by
    change x (clip t) = x t
    rw [show clip t = ⟨t, ht⟩ from projIcc_of_mem hab ht]
  refine ⟨y, ?_, (hxy t₀ (hmem t₀ ht₀)).trans hx₀, ?_⟩
  · have hcont : Continuous (fun t : s => x t) :=
      continuousOn_iff_continuous_domRestrict.mp (HasDerivWithinAt.continuousOn hx)
    exact hcont.comp continuous_projIcc
  · intro t ht
    have hn : s ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    rw [hxy t (hmem t ht)]
    apply ((hx t (hmem t ht)).hasDerivAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with r hr
    exact hxy r hr


/-- The transport flow preserves strict order and maps each closed label
interval onto the interval bounded by its transported endpoints. -/
theorem exists_transportFlowOn
    {δ a b t₀ : ℝ} (hδ : 2 < δ) (ht₀ : t₀ ∈ Icc a b) {p : ℝ → ℝ}
    (hp : ContinuousOn p (Icc a b)) :
    ∃ flow : ℝ → ℝ → ℝ,
      (∀ x : ℝ, flow x t₀ = x ∧ ∀ t ∈ Icc a b,
        HasDerivWithinAt (flow x) (transportVelocity δ hδ p t (flow x t)) (Icc a b) t) ∧
      ∀ t ∈ Icc a b, StrictMono (fun x => flow x t) ∧
        Function.Surjective (fun x => flow x t) ∧
        ∀ l r : ℝ, (fun x => flow x t) '' Icc l r = Icc (flow l t) (flow r t) := by
  choose flow hflow using exists_transportCharacteristicOn hδ ht₀ hp
  refine ⟨flow, hflow, fun t ht => ?_⟩
  have hMono : StrictMono (fun x => flow x t) := by
    intro x y hxy
    by_contra! h
    have h₀ : flow x t₀ < flow y t₀ := by simpa only [(hflow x).1, (hflow y).1] using hxy
    have hx := HasDerivWithinAt.continuousOn (hflow x).2
    have hy := HasDerivWithinAt.continuousOn (hflow y).2
    obtain ⟨s, hs, heq⟩ := isPreconnected_Icc.intermediate_value₂ ht₀ ht hx hy h₀.le h
    exact h₀.ne (transportCharacteristicOn_eqOn hδ hs hp (hflow x).2 (hflow y).2 heq ht₀)
  have hSurj : Function.Surjective (fun x => flow x t) := by
    intro y
    obtain ⟨path, hy, hpath⟩ := exists_transportCharacteristicOn hδ ht hp y
    exact ⟨path t₀,
      (transportCharacteristicOn_eqOn hδ ht₀ hp (hflow (path t₀)).2
        hpath (hflow (path t₀)).1 ht).trans hy⟩
  refine ⟨hMono, hSurj, fun l r => ?_⟩
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hMono.monotone hx.1, hMono.monotone hx.2⟩
  · intro hy
    obtain ⟨x, rfl⟩ := hSurj y
    exact ⟨x, ⟨hMono.le_iff_le.mp hy.1, hMono.le_iff_le.mp hy.2⟩, rfl⟩


/-- The transport flow on a finite nonnegative time interval has continuous
trajectories and ordinary time derivatives through both endpoints. -/
theorem exists_transportFlow
    {δ T : ℝ} (hδ : 2 < δ) (hT : 0 ≤ T) {p : ℝ → ℝ}
    (hp : Continuous p) :
    ∃ flow : ℝ → ℝ → ℝ,
      (∀ x : ℝ, Continuous (flow x) ∧ flow x 0 = x ∧ ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt (flow x) (transportVelocity δ hδ p t (flow x t)) t) ∧
      ∀ t ∈ Icc (0 : ℝ) T, StrictMono (fun x => flow x t) ∧
        Function.Surjective (fun x => flow x t) ∧
        ∀ l r : ℝ, (fun x => flow x t) '' Icc l r = Icc (flow l t) (flow r t) := by
  let domain := Icc (-1 : ℝ) (T + 1)
  have hBounds : (-1 : ℝ) ≤ T + 1 := by linarith
  have hmem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) T) : t ∈ domain :=
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h₀ : (0 : ℝ) ∈ domain := hmem 0 ⟨le_rfl, hT⟩
  obtain ⟨X, hX, hImage⟩ := exists_transportFlowOn hδ h₀ hp.continuousOn
  let clip := projIcc (-1 : ℝ) (T + 1) hBounds
  let flow (x t : ℝ) := X x (clip t)
  have hclip (x t : ℝ) (ht : t ∈ domain) : flow x t = X x t := by
    change X x (clip t) = X x t
    rw [show clip t = ⟨t, ht⟩ from projIcc_of_mem hBounds ht]
  have hXcont (x : ℝ) : Continuous (fun t : domain => X x t) :=
    (HasDerivWithinAt.continuousOn (hX x).2).domRestrict
  refine ⟨flow, fun x => ⟨(hXcont x).comp continuous_projIcc,
    (hclip x 0 h₀).trans (hX x).1, ?_⟩, ?_⟩
  · intro t ht
    have hn : domain ∈ 𝓝 t := Icc_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    rw [hclip x t (hmem t ht)]
    apply (((hX x).2 t (hmem t ht)).hasDerivAt hn).congr_of_eventuallyEq
    filter_upwards [hn] with r hr
    exact hclip x r hr
  · intro t ht
    have ht' := hmem t ht
    obtain ⟨hMono, hSurj, hIcc⟩ := hImage t ht'
    have hEq : (fun x => flow x t) = (fun x => X x t) := funext fun x => hclip x t ht'
    refine ⟨by rwa [hEq], by rwa [hEq], fun l r => ?_⟩
    calc
      (fun x => flow x t) '' Icc l r = (fun x => X x t) '' Icc l r := by rw [hEq]
      _ = Icc (X l t) (X r t) := hIcc l r
      _ = Icc (flow l t) (flow r t) :=
        congrArg₂ Icc (hclip l t ht').symm (hclip r t ht').symm

end DropFormation.Manuscript.S04.Prop02FlowODE
