import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Absorption in the exterior smoothing estimate

The frozen maximal-regularity bound
for the cutoff equation is the input from Lemma 7.3. The operator variation,
transport, and forcing bounds give the perturbation estimate in Appendix G.2.
-/

namespace DropFormation.Manuscript.AppG.ExteriorAbsorption

open Set

section CompactTimeNorm

variable {E : Type*} [NormedAddCommGroup E]

/-- The restriction of a continuous path to the compact time interval. -/
noncomputable def restrictTimePath {u : ℝ → E} {a b : ℝ}
    (hu : ContinuousOn u (Icc a b)) : C(Icc a b, E) :=
  ⟨fun t => u t, hu.domRestrict⟩

theorem norm_restrictTimePath_eq_sSup {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) :
    ‖restrictTimePath hu‖ = sSup ((fun t => ‖u t‖) '' Icc a b) := by
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hbdd : BddAbove ((fun t => ‖u t‖) '' Icc a b) := isCompact_Icc.bddAbove_image hu.norm
  have hnorm : 0 ≤ sSup ((fun t => ‖u t‖) '' Icc a b) :=
    (norm_nonneg (u a)).trans (le_csSup hbdd (mem_image_of_mem _ ha))
  refine le_antisymm (((restrictTimePath hu).norm_le hnorm).mpr ?_) ?_
  · intro t
    exact le_csSup hbdd (mem_image_of_mem _ t.property)
  · refine csSup_le ⟨‖u a‖, mem_image_of_mem _ ha⟩ ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (restrictTimePath hu).norm_coe_le_norm ⟨t, ht⟩

end CompactTimeNorm

section Absorption

variable {J X₀ X₁ : Type*} [TopologicalSpace J] [CompactSpace J]
  [NormedAddCommGroup X₀] [NormedSpace ℝ X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁]

/-- The same path measured in the lower norm through the continuous inclusion. -/
def lowerPath (ι : X₁ →L[ℝ] X₀) (Y : C(J, X₁)) : C(J, X₀) :=
  ⟨fun s => ι (Y s), ι.continuous.comp Y.continuous⟩

/-- Apply the frozen maximal-regularity bound to the exact residual of the
translated cutoff equation. The intended compact domain is `Icc (t - d) t`. -/
theorem exterior_maximalReg_inequality {C C₀ Cℓ Cℓν ell ν d : ℝ}
    (ι : X₁ →L[ℝ] X₀) (Y : C(J, X₁)) (transport forcing residual : C(J, X₀))
    (shifted : J → X₁ →L[ℝ] X₀) (frozen : X₁ →L[ℝ] X₀)
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hCℓ : 0 ≤ Cℓ) (hCℓν : 0 ≤ Cℓν)
    (hell : 0 ≤ ell) (hν : 0 ≤ ν) (hd : 0 < d)
    (hVariation : ∀ s, ‖shifted s - frozen‖ ≤ C * d)
    (hTransport : ∀ s, ‖transport s‖ ≤
      (C * ell + ν * Cℓ) * ‖Y s‖ + Cℓν * ‖ι (Y s)‖)
    (hForce : ∀ s, ‖forcing s‖ ≤ Cℓ * (1 + 2 / d))
    (hResidual : ∀ s, residual s = (shifted s - frozen) (Y s) - transport s + forcing s)
    (hMR : ‖Y‖ ≤ C₀ * ‖residual‖) :
    ‖Y‖ ≤ C₀ * ((C * ell + ν * Cℓ + C * d) * ‖Y‖ +
      Cℓν * ‖lowerPath ι Y‖ + Cℓ * (1 + 2 / d)) := by
  have hVariation₀ : 0 ≤ C * d := mul_nonneg hC hd.le
  have hTransport₀ : 0 ≤ C * ell + ν * Cℓ := add_nonneg (mul_nonneg hC hell) (mul_nonneg hν hCℓ)
  have hBound₀ : 0 ≤ (C * ell + ν * Cℓ + C * d) * ‖Y‖ +
      Cℓν * ‖lowerPath ι Y‖ + Cℓ * (1 + 2 / d) := by positivity
  apply hMR.trans
  apply mul_le_mul_of_nonneg_left _ hC₀
  apply (residual.norm_le hBound₀).mpr
  intro s
  have hOp : ‖(shifted s - frozen) (Y s)‖ ≤ (C * d) * ‖Y‖ :=
    ((shifted s - frozen).le_opNorm (Y s)).trans
      (mul_le_mul (hVariation s) (Y.norm_coe_le_norm s) (norm_nonneg _) hVariation₀)
  have hLow : ‖ι (Y s)‖ ≤ ‖lowerPath ι Y‖ := (lowerPath ι Y).norm_coe_le_norm s
  have hTr : ‖transport s‖ ≤ (C * ell + ν * Cℓ) * ‖Y‖ + Cℓν * ‖lowerPath ι Y‖ :=
    (hTransport s).trans (add_le_add
      (mul_le_mul_of_nonneg_left (Y.norm_coe_le_norm s) hTransport₀)
      (mul_le_mul_of_nonneg_left hLow hCℓν))
  rw [hResidual s]
  calc
    _ ≤ ‖(shifted s - frozen) (Y s)‖ + ‖transport s‖ + ‖forcing s‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (C * d) * ‖Y‖ + ((C * ell + ν * Cℓ) * ‖Y‖ + Cℓν * ‖lowerPath ι Y‖) +
          Cℓ * (1 + 2 / d) := add_le_add (add_le_add hOp hTr) (hForce s)
    _ = _ := by ring

theorem absorb_exterior_time_norm {C C₀ Cℓ Cℓν ell ν d N₁ N₀ : ℝ} (hN₁ : 0 ≤ N₁)
    (hSmall : C₀ * (C * ell + ν * Cℓ + C * d) ≤ 1 / 2)
    (hEstimate : N₁ ≤ C₀ * ((C * ell + ν * Cℓ + C * d) * N₁ + Cℓν * N₀ +
      Cℓ * (1 + 2 / d))) :
    N₁ ≤ 2 * C₀ * (Cℓν * N₀ + Cℓ * (1 + 2 / d)) := by
  let k := C * ell + ν * Cℓ + C * d
  let B := Cℓν * N₀ + Cℓ * (1 + 2 / d)
  have hLead : (C₀ * k) * N₁ ≤ (1 / 2) * N₁ := mul_le_mul_of_nonneg_right hSmall hN₁
  have hMain : N₁ ≤ (C₀ * k) * N₁ + C₀ * B := by
    calc
      N₁ ≤ C₀ * ((C * ell + ν * Cℓ + C * d) * N₁ + Cℓν * N₀ + Cℓ * (1 + 2 / d)) := hEstimate
      _ = (C₀ * k) * N₁ + C₀ * B := by dsimp only [k, B]; ring
  have hBound : N₁ ≤ (1 / 2) * N₁ + C₀ * B :=
    hMain.trans (add_le_add hLead le_rfl)
  change N₁ ≤ 2 * C₀ * B
  rw [mul_assoc]
  linarith only [hBound]

/-- The lower-order cutoff bound makes the recovered time norm uniform. -/
theorem exterior_time_norm_bound {C C₀ Cℓ Cℓν ell ν d : ℝ}
    (ι : X₁ →L[ℝ] X₀) (Y : C(J, X₁)) (hC₀ : 0 ≤ C₀) (hCℓ : 0 ≤ Cℓ)
    (hCℓν : 0 ≤ Cℓν) (hLow : ∀ s, ‖ι (Y s)‖ ≤ Cℓ)
    (hSmall : C₀ * (C * ell + ν * Cℓ + C * d) ≤ 1 / 2)
    (hEstimate : ‖Y‖ ≤ C₀ * ((C * ell + ν * Cℓ + C * d) * ‖Y‖ +
      Cℓν * ‖lowerPath ι Y‖ + Cℓ * (1 + 2 / d))) :
    ‖Y‖ ≤ 2 * C₀ * (Cℓν * Cℓ + Cℓ * (1 + 2 / d)) := by
  have hLowNorm : ‖lowerPath ι Y‖ ≤ Cℓ := ((lowerPath ι Y).norm_le hCℓ).mpr hLow
  exact (absorb_exterior_time_norm (norm_nonneg Y) hSmall hEstimate).trans
    (mul_le_mul_of_nonneg_left
      (add_le_add (mul_le_mul_of_nonneg_left hLowNorm hCℓν) le_rfl)
      (mul_nonneg (by norm_num) hC₀))

end Absorption

private theorem exists_lt_and_mul_le {K limit budget : ℝ}
    (hK : 0 ≤ K) (hLimit : 0 < limit) (hBudget : 0 < budget) :
    ∃ x : ℝ, 0 < x ∧ x < limit ∧ K * x ≤ budget := by
  let x := min (limit / 2) (budget / (K + 1))
  have hK₁ : 0 < K + 1 := add_pos_of_nonneg_of_pos hK zero_lt_one
  have hx : 0 < x := lt_min (half_pos hLimit) (div_pos hBudget hK₁)
  refine ⟨x, hx, (min_le_left _ _).trans_lt (half_lt_self hLimit), ?_⟩
  calc
    K * x ≤ (K + 1) * x := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hx.le
    _ ≤ (K + 1) * (budget / (K + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hK₁.le
    _ = budget := by rw [mul_comm, div_mul_cancel₀ _ hK₁.ne']

/-- Choose the spatial radius, interpolation parameter, and time-window
length in that order. The spatial-cutoff constant may depend on the radius. -/
theorem exists_exterior_absorption_parameters {C C₀ ellMax : ℝ}
    (hC : 0 ≤ C) (hC₀ : 0 ≤ C₀) (hellMax : 0 < ellMax)
    (Cℓ νMax : ℝ → ℝ) (dMax : ℝ → ℝ → ℝ)
    (hCℓ : ∀ ell > 0, 0 ≤ Cℓ ell) (hνMax : ∀ ell > 0, 0 < νMax ell)
    (hdMax : ∀ ell > 0, ∀ ν > 0, 0 < dMax ell ν) :
    ∃ ell : ℝ, 0 < ell ∧ ell < ellMax ∧ ∃ ν : ℝ, 0 < ν ∧ ν < νMax ell ∧
      ∃ d : ℝ, 0 < d ∧ d < dMax ell ν ∧ d < 1 ∧ C₀ * (C * ell + ν * Cℓ ell + C * d) < 1 / 2 := by
  let budget : ℝ := (1 / 8) / (C₀ + 1)
  have hC₀₁ : 0 < C₀ + 1 := add_pos_of_nonneg_of_pos hC₀ zero_lt_one
  have hb : 0 < budget := div_pos (by norm_num) hC₀₁
  obtain ⟨ell, hell, hellMax', hEll⟩ := exists_lt_and_mul_le hC hellMax hb
  obtain ⟨ν, hν, hνMax', hNu⟩ := exists_lt_and_mul_le (hCℓ ell hell) (hνMax ell hell) hb
  obtain ⟨d, hd, hD, hTime⟩ := exists_lt_and_mul_le hC (lt_min (hdMax ell hell ν hν) zero_lt_one) hb
  refine ⟨ell, hell, hellMax', ν, hν, hνMax', d, hd,
    hD.trans_le (min_le_left _ _), hD.trans_le (min_le_right _ _), ?_⟩
  have hNu' : ν * Cℓ ell ≤ budget := by simpa only [mul_comm] using hNu
  have hBound : C * ell + ν * Cℓ ell + C * d ≤ 3 * budget := by
    calc
      _ ≤ budget + budget + budget := add_le_add (add_le_add hEll hNu') hTime
      _ = _ := by ring
  have hCancel : (C₀ + 1) * budget = 1 / 8 := by
    dsimp only [budget]
    rw [mul_comm, div_mul_cancel₀ _ hC₀₁.ne']
  calc
    _ ≤ C₀ * (3 * budget) := mul_le_mul_of_nonneg_left hBound hC₀
    _ ≤ (C₀ + 1) * (3 * budget) :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (by positivity)
    _ = 3 / 8 := by
      calc
        _ = 3 * ((C₀ + 1) * budget) := by ring
        _ = _ := by rw [hCancel]; norm_num
    _ < 1 / 2 := by norm_num

end DropFormation.Manuscript.AppG.ExteriorAbsorption
