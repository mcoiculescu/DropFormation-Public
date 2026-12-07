import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Order.Compact

/-!
# Hölder estimates for the fourth-order chart profile

The chain rule represents every derivative of the profile composition as a
smooth function of the corresponding finite jet. These functions have bounded
values and derivatives on a fixed compact convex box of jets.
-/

namespace DropFormation.Manuscript.S06.Prop01ChartProfileJets

open Set
open scoped BigOperators ContDiff

noncomputable section

private theorem contDiffAt_iteratedDeriv_one {f : ℝ → ℝ} {x : ℝ} {n j : ℕ}
    (h : ContDiffAt ℝ (n : ℕ∞ω) f x) (hj : j < n) :
    ContDiffAt ℝ 1 (iteratedDeriv j f) x := by
  have hjn : 1 + j ≤ n := by omega
  have hle : 1 + (j : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hjn
  rw [iteratedDeriv_eq_equiv_comp]
  exact (ContinuousMultilinearMap.piFieldEquiv ℝ (Fin j) ℝ).symm.contDiff.contDiffAt.comp x
    (h.iteratedFDeriv_right hle)

private def jetVector (n : ℕ) (X : ℝ → ℝ) (x : ℝ) : Fin (n + 1) → ℝ :=
  fun j => iteratedDeriv j.val X x

private def jetBox (n : ℕ) (a b B : ℝ) : Set (Fin (n + 1) → ℝ) :=
  (univ.pi fun _ => Icc (-B) B) ∩ (fun v => v 0) ⁻¹' Icc a b

private theorem isCompact_jetBox (n : ℕ) (a b B : ℝ) : IsCompact (jetBox n a b B) := by
  unfold jetBox
  exact (isCompact_univ_pi (s := fun _ : Fin (n + 1) => Icc (-B) B) fun _ =>
    isCompact_Icc).inter_right (isClosed_Icc.preimage (continuous_apply (0 : Fin (n + 1))))

private theorem convex_jetBox (n : ℕ) (a b B : ℝ) : Convex ℝ (jetBox n a b B) := by
  unfold jetBox
  refine Convex.inter ?_ ?_
  · exact convex_pi (fun _ _ => convex_Icc _ _)
  · exact (convex_Icc a b).linear_preimage
      (LinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) 0)

private def compJet (n : ℕ) (G : ℝ → ℝ) (i : Fin (n + 1))
    (v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ p : OrderedFinpartition i.val,
    iteratedDeriv p.length G (v 0) * ∏ j : Fin p.length,
      v ⟨p.partSize j, (p.partSize_le j).trans_lt i.isLt⟩

private theorem compJet_eq {n : ℕ} {G X : ℝ → ℝ} {x : ℝ} (i : Fin (n + 1))
    (hG : ContDiffAt ℝ (n : ℕ∞ω) G (X x)) (hX : ContDiffAt ℝ (n : ℕ∞ω) X x) :
    compJet n G i (jetVector n X x) = iteratedDeriv i.val (G ∘ X) x := by
  have hi : i.val ≤ n := Nat.le_of_lt_succ i.isLt
  rw [iteratedDeriv_comp_eq_sum_orderedFinpartition hG hX (by exact_mod_cast hi)]
  simp only [compJet, jetVector, Fin.val_zero, iteratedDeriv_zero]

private theorem contDiffAt_compJet {n : ℕ} {a b B : ℝ} {G : ℝ → ℝ}
    (hG : ∀ t ∈ Icc a b, ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) G t)
    (i : Fin (n + 1)) {v : Fin (n + 1) → ℝ} (hv : v ∈ jetBox n a b B) :
    ContDiffAt ℝ 1 (compJet n G i) v := by
  have hProj (j : Fin (n + 1)) : ContDiff ℝ 1 (fun v : Fin (n + 1) → ℝ => v j) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => ℝ) j).contDiff
  unfold compJet
  apply ContDiffAt.sum
  intro p hp
  have hv₀ : v 0 ∈ Icc a b := hv.2
  have hOuter := contDiffAt_iteratedDeriv_one (hG (v 0) hv₀) (p.length_le.trans_lt i.isLt)
  refine (hOuter.comp v (hProj 0).contDiffAt).mul ?_
  apply contDiffAt_prod
  intro j hj
  exact (hProj ⟨p.partSize j, (p.partSize_le j).trans_lt i.isLt⟩).contDiffAt

private theorem compJet_bounds {n : ℕ} {a b B : ℝ} {G : ℝ → ℝ}
    (hG : ∀ t ∈ Icc a b, ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) G t)
    (i : Fin (n + 1)) : ∃ A D : ℝ, 0 ≤ A ∧ 0 ≤ D ∧
      (∀ v ∈ jetBox n a b B, |compJet n G i v| ≤ A) ∧
      ∀ v ∈ jetBox n a b B, ∀ w ∈ jetBox n a b B,
        |compJet n G i v - compJet n G i w| ≤ D * ‖v - w‖ := by
  let J := jetBox n a b B
  let F := compJet n G i
  have hJc : IsCompact J := isCompact_jetBox n a b B
  have hJv : Convex ℝ J := convex_jetBox n a b B
  have hReg (v : Fin (n + 1) → ℝ) (hv : v ∈ J) : ContDiffAt ℝ 1 F v :=
    contDiffAt_compJet hG i hv
  have hVal : ContinuousOn F J := fun v hv => (hReg v hv).continuousAt.continuousWithinAt
  have hD : ContinuousOn (fderiv ℝ F) J := fun v hv =>
    ((hReg v hv).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨A, hA⟩ := hJc.bddAbove_image hVal.abs
  obtain ⟨D, hD₀⟩ := hJc.bddAbove_image hD.norm
  refine ⟨max 0 A, max 0 D, le_max_left _ _, le_max_left _ _, ?_, ?_⟩
  · intro v hv
    exact (hA (mem_image_of_mem _ hv)).trans (le_max_right _ _)
  · intro v hv w hw
    have hBound : ∀ z ∈ J, ‖fderiv ℝ F z‖ ≤ max 0 D := fun z hz =>
      (hD₀ (mem_image_of_mem _ hz)).trans (le_max_right _ _)
    have hDeriv (z : Fin (n + 1) → ℝ) (hz : z ∈ J) :
        HasFDerivWithinAt F (fderiv ℝ F z) J z :=
      ((hReg z hz).differentiableAt (by norm_num)).hasFDerivAt.hasFDerivWithinAt
    simpa only [Real.norm_eq_abs] using hJv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      hDeriv hBound hw hv

private theorem jetVector_mem_jetBox {n : ℕ} {a b B x : ℝ} {X : ℝ → ℝ}
    (hRange : X x ∈ Icc a b) (hX : ∀ j ≤ n, |iteratedDeriv j X x| ≤ B) :
    jetVector n X x ∈ jetBox n a b B := by
  refine ⟨?_, ?_⟩
  · intro j hj
    exact abs_le.mp (hX j (Nat.le_of_lt_succ j.isLt))
  · simpa only [mem_preimage, jetVector, Fin.val_zero, iteratedDeriv_zero] using hRange

private theorem jetVector_holder {n : ℕ} {B α : ℝ} {K V : Set ℝ} {X : ℝ → ℝ}
    (hB : 0 ≤ B) (hα : 0 ≤ α) (hα₁ : α ≤ 1) (hK : Convex ℝ K)
    (hSmall : K ⊆ Icc (-1 : ℝ) 1) (hV : IsOpen V) (hKV : K ⊆ V)
    (hX : ContDiffOn ℝ (n : ℕ∞ω) X V)
    (hSup : ∀ j ≤ n, ∀ x ∈ K, |iteratedDeriv j X x| ≤ B)
    (hHolder : ∀ x ∈ K, ∀ y ∈ K,
      |iteratedDeriv n X x - iteratedDeriv n X y| ≤ B * |x - y| ^ α)
    {x y : ℝ} (hx : x ∈ K) (hy : y ∈ K) :
    ‖jetVector n X x - jetVector n X y‖ ≤ max B (B * (2 : ℝ) ^ (1 - α)) * |x - y| ^ α := by
  let C := max B (B * (2 : ℝ) ^ (1 - α))
  let d := |x - y|
  change ‖jetVector n X x - jetVector n X y‖ ≤ C * d ^ α
  have hC : 0 ≤ C := hB.trans (le_max_left _ _)
  have hd : 0 ≤ d := abs_nonneg _
  have hd₂ : d ≤ 2 := by
    obtain ⟨hx₀, hx₁⟩ := hSmall hx
    obtain ⟨hy₀, hy₁⟩ := hSmall hy
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hPow : d ≤ (2 : ℝ) ^ (1 - α) * d ^ α := by
    calc
      d = d ^ (1 - α) * d ^ α := by
        rw [← Real.rpow_add_of_nonneg hd (sub_nonneg.mpr hα₁) hα, sub_add_cancel,
          Real.rpow_one]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow hd hd₂ (sub_nonneg.mpr hα₁)) (Real.rpow_nonneg hd _)
  refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC (Real.rpow_nonneg hd _))).mpr fun j => ?_
  change ‖iteratedDeriv j.val X x - iteratedDeriv j.val X y‖ ≤ C * d ^ α
  rw [Real.norm_eq_abs]
  have hj : j.val ≤ n := Nat.le_of_lt_succ j.isLt
  rcases lt_or_eq_of_le hj with hlt | heq
  · have hDeriv (t : ℝ) (ht : t ∈ K) :
        HasDerivWithinAt (iteratedDeriv j.val X) (iteratedDeriv (j.val + 1) X t) K t := by
      have hAt := (hX t (hKV ht)).contDiffAt (hV.mem_nhds (hKV ht))
      simpa only [iteratedDeriv_succ] using
        (((contDiffAt_iteratedDeriv_one hAt hlt).differentiableAt (by norm_num)).hasDerivAt.hasDerivWithinAt :
          HasDerivWithinAt (iteratedDeriv j.val X) (deriv (iteratedDeriv j.val X) t) K t)
    have hLip := hK.norm_image_sub_le_of_norm_hasDerivWithin_le hDeriv
      (fun t ht => by simpa only [Real.norm_eq_abs] using hSup (j.val + 1) hlt t ht) hy hx
    calc
      _ ≤ B * d := by simpa only [Real.norm_eq_abs, d] using hLip
      _ ≤ (B * (2 : ℝ) ^ (1 - α)) * d ^ α := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left hPow hB
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hd _)
  · rw [heq]
    exact (hHolder x hx y hy).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd _))

/-- A uniform Hölder bound for composition with an outer function having one
more continuous derivative than the inner function. -/
theorem exists_comp_jet_bounds {n : ℕ} {a b B α : ℝ} {G : ℝ → ℝ}
    (hG : ∀ t ∈ Icc a b, ContDiffAt ℝ ((n + 1 : ℕ) : ℕ∞ω) G t)
    (hB : 0 ≤ B) (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K V : Set ℝ) (X : ℝ → ℝ),
      Convex ℝ K → K ⊆ Icc (-1 : ℝ) 1 → IsOpen V → K ⊆ V → ContDiffOn ℝ (n : ℕ∞ω) X V →
      (∀ x ∈ K, X x ∈ Icc a b) →
      (∀ j ≤ n, ∀ x ∈ K, |iteratedDeriv j X x| ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, |iteratedDeriv n X x - iteratedDeriv n X y| ≤ B * |x - y| ^ α) →
      (∀ j ≤ n, ∀ x ∈ K, |iteratedDeriv j (G ∘ X) x| ≤ C) ∧
      ∀ j ≤ n, ∀ x ∈ K, ∀ y ∈ K,
        |iteratedDeriv j (G ∘ X) x - iteratedDeriv j (G ∘ X) y| ≤ C * |x - y| ^ α := by
  classical
  choose A D hA hD hValue hLip using fun i => compJet_bounds (B := B) hG i
  let Cₓ := max B (B * (2 : ℝ) ^ (1 - α))
  let C := ∑ i : Fin (n + 1), (A i + D i * Cₓ)
  have hCₓ : 0 ≤ Cₓ := hB.trans (le_max_left _ _)
  have hTerm (i : Fin (n + 1)) : A i + D i * Cₓ ≤ C :=
    Finset.single_le_sum (fun j _ => add_nonneg (hA j) (mul_nonneg (hD j) hCₓ))
      (Finset.mem_univ i)
  have hDomA (i : Fin (n + 1)) : A i ≤ C :=
    (le_add_of_nonneg_right (mul_nonneg (hD i) hCₓ)).trans (hTerm i)
  have hDomD (i : Fin (n + 1)) : D i * Cₓ ≤ C := (le_add_of_nonneg_left (hA i)).trans (hTerm i)
  refine ⟨C, (hA 0).trans (hDomA 0), ?_⟩
  intro K V X hK hSmall hV hKV hX hRange hSup hHolder
  have hJet (x : ℝ) (hx : x ∈ K) : jetVector n X x ∈ jetBox n a b B :=
    jetVector_mem_jetBox (hRange x hx) (fun j hj => hSup j hj x hx)
  have hEq (i : Fin (n + 1)) (x : ℝ) (hx : x ∈ K) :
      compJet n G i (jetVector n X x) = iteratedDeriv i.val (G ∘ X) x :=
    compJet_eq i ((hG (X x) (hRange x hx)).of_le (by exact_mod_cast Nat.le_succ n))
      ((hX x (hKV hx)).contDiffAt (hV.mem_nhds (hKV hx)))
  constructor
  · intro j hj x hx
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    rw [← hEq i x hx]
    exact (hValue i _ (hJet x hx)).trans (hDomA i)
  · intro j hj x hx y hy
    let i : Fin (n + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
    rw [← hEq i x hx, ← hEq i y hy]
    calc
      _ ≤ D i * ‖jetVector n X x - jetVector n X y‖ := hLip i _ (hJet x hx) _ (hJet y hy)
      _ ≤ (D i * Cₓ) * |x - y| ^ α := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (jetVector_holder hB hα hα₁ hK hSmall hV hKV hX hSup hHolder hx hy) (hD i)
      _ ≤ C * |x - y| ^ α :=
        mul_le_mul_of_nonneg_right (hDomD i) (Real.rpow_nonneg (abs_nonneg _) _)

/-- The profile expression in the signed chart, before taking its square root. -/
def chartProfile (c x : ℝ) : ℝ := (x - 1) * (x + c) ^ c

/-- The scalar profile expression is smooth wherever its power base is positive. -/
theorem contDiffAt_chartProfile {c t : ℝ} {k : ℕ∞ω} (ht : 0 < t + c) :
    ContDiffAt ℝ k (chartProfile c) t :=
  (contDiffAt_id.sub contDiffAt_const).mul
    ((contDiffAt_id.add contDiffAt_const).rpow_const_of_ne ht.ne')

/-- Smoothness of the chart profile follows from the inner height and its positive power base. -/
theorem contDiffAt_chartProfile_comp {c x : ℝ} {k : ℕ∞ω} {X : ℝ → ℝ}
    (hX : ContDiffAt ℝ k X x) (hBase : 0 < X x + c) :
    ContDiffAt ℝ k (chartProfile c ∘ X) x :=
  (contDiffAt_chartProfile hBase).comp x hX

/-- The positive-base chart profile extends with the same differentiability to
an open convex neighborhood of the compact core. -/
theorem exists_chartProfile_convex_neighborhood {c : ℝ} {k : ℕ∞ω} {K V : Set ℝ} {X : ℝ → ℝ}
    (hKc : IsCompact K) (hK : Convex ℝ K) (hV : IsOpen V) (hKV : K ⊆ V)
    (hX : ContDiffOn ℝ k X V) (hBase : ∀ x ∈ K, 0 < X x + c) :
    ∃ W : Set ℝ, IsOpen W ∧ Convex ℝ W ∧ K ⊆ W ∧ ContDiffOn ℝ k (chartProfile c ∘ X) W := by
  let U := V ∩ (fun x => X x + c) ⁻¹' Ioi 0
  have hU : IsOpen U := (hX.continuousOn.add continuousOn_const).isOpen_inter_preimage hV isOpen_Ioi
  have hKU : K ⊆ U := fun x hx => ⟨hKV hx, hBase x hx⟩
  obtain ⟨r, hr, hW⟩ := hKc.exists_thickening_subset_open hU hKU
  refine ⟨Metric.thickening r K, Metric.isOpen_thickening, hK.thickening r,
    Metric.self_subset_thickening hr K, ?_⟩
  intro x hx
  have hxU : x ∈ U := hW hx
  exact (contDiffAt_chartProfile_comp ((hX x hxU.1).contDiffAt (hV.mem_nhds hxU.1))
    hxU.2).contDiffWithinAt

/-- The chart profile has uniformly bounded jets and Hölder increments through
order four. The constant depends only on the prescribed inner bound, exponent,
and profile parameter. -/
theorem exists_chartProfile_jet_bounds (c B α : ℝ) (hc : 0 < c) (hB : 0 ≤ B)
    (hα : 0 ≤ α) (hα₁ : α ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K V : Set ℝ) (X : ℝ → ℝ),
      Convex ℝ K → K ⊆ Icc (-1 : ℝ) 1 → IsOpen V → K ⊆ V → ContDiffOn ℝ 4 X V →
      (∀ x ∈ K, 1 ≤ X x) →
      (∀ j ≤ 4, ∀ x ∈ K, |iteratedDeriv j X x| ≤ B) →
      (∀ x ∈ K, ∀ y ∈ K, |iteratedDeriv 4 X x - iteratedDeriv 4 X y| ≤ B * |x - y| ^ α) →
      (∀ j ≤ 4, ∀ x ∈ K, |iteratedDeriv j (chartProfile c ∘ X) x| ≤ C) ∧
      ∀ j ≤ 4, ∀ x ∈ K, ∀ y ∈ K,
        |iteratedDeriv j (chartProfile c ∘ X) x - iteratedDeriv j (chartProfile c ∘ X) y| ≤
          C * |x - y| ^ α := by
  have hG (t : ℝ) (ht : t ∈ Icc (1 : ℝ) B) : ContDiffAt ℝ 5 (chartProfile c) t := by
    have ht₀ : 0 < t + c := add_pos_of_nonneg_of_pos (zero_le_one.trans ht.1) hc
    exact contDiffAt_chartProfile ht₀
  obtain ⟨C, hC, hBounds⟩ := exists_comp_jet_bounds (n := 4) hG hB hα hα₁
  refine ⟨C, hC, ?_⟩
  intro K V X hK hSmall hV hKV hX hPos hSup hHolder
  refine hBounds K V X hK hSmall hV hKV hX ?_ hSup hHolder
  exact fun x hx => ⟨hPos x hx, (le_abs_self (X x)).trans (by
    simpa only [iteratedDeriv_zero] using hSup 0 (by norm_num) x hx)⟩

end

end DropFormation.Manuscript.S06.Prop01ChartProfileJets
