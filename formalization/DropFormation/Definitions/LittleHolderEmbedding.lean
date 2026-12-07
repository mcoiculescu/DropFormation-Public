import DropFormation.Definitions.LittleHolderLinear
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Embeddings between little Hölder exponents on the periodic circle
-/

open scoped ENNReal

namespace DropFormation

variable {L α β : ℝ} {k : ℕ}

/-- A bound for the effect of decreasing the Hölder exponent on the circle. -/
noncomputable def holderExponentFactor (L α β : ℝ) : ℝ :=
  (max 1 (L / 2)) ^ (β - α)

private theorem one_le_holderExponentFactor (hαβ : α ≤ β) :
    1 ≤ holderExponentFactor L α β :=
  Real.one_le_rpow (le_max_left _ _) (sub_nonneg.mpr hαβ)

private theorem divide_rpow_lower_exponent {d n : ℝ} (hd : 0 < d) :
    n / d ^ α = d ^ (β - α) * (n / d ^ β) := by
  have hpow : d ^ β = d ^ (β - α) * d ^ α := by
    rw [← Real.rpow_add hd]
    congr 1
    abel
  rw [hpow, ← mul_div_assoc, mul_div_mul_left _ _
    (Real.rpow_pos_of_pos hd (β - α)).ne']

theorem holderEDist_le_of_exponent_le (hL : 0 < L) (hαβ : α ≤ β)
    (f g : AddCircle L → ℝ) :
    holderEDist L k α f g ≤
      ENNReal.ofReal (holderExponentFactor L α β) * holderEDist L k β f g := by
  let C := holderExponentFactor L α β
  have hC : 1 ≤ C := one_le_holderExponentFactor hαβ
  have hC₀ : 0 ≤ C := zero_le_one.trans hC
  have hjet : holderJetEDist L k f g ≤ ENNReal.ofReal C * holderJetEDist L k f g := by
    calc
      _ = 1 * holderJetEDist L k f g := by rw [one_mul]
      _ ≤ _ := mul_le_mul' (by simpa using ENNReal.ofReal_le_ofReal hC) le_rfl
  have hinc : holderIncrementEDist L k α f g ≤
      ENNReal.ofReal C * holderIncrementEDist L k β f g := by
    unfold holderIncrementEDist
    simp only [ENNReal.mul_iSup]
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    refine le_trans ?_ (le_iSup₂_of_le x y le_rfl)
    split_ifs with hxy
    · simp
    let d := dist (x : AddCircle L) (y : AddCircle L)
    have hd : 0 < d := dist_pos.mpr hxy
    have hdiam : d ≤ max 1 (L / 2) := by
      change dist (x : AddCircle L) (y : AddCircle L) ≤ _
      rw [dist_eq_norm]
      simpa [abs_of_pos hL] using
        (AddCircle.norm_le_half_period L hL.ne' (x := (x : AddCircle L) - y)).trans
          (le_max_right 1 (|L| / 2))
    have hdα : 0 < d ^ α := Real.rpow_pos_of_pos hd _
    have hdβ : 0 < d ^ β := Real.rpow_pos_of_pos hd _
    have hexp : d ^ (β - α) ≤ C := Real.rpow_le_rpow hd.le hdiam (sub_nonneg.mpr hαβ)
    rw [edist_dist, ← ENNReal.ofReal_div_of_pos hdα, ← ENNReal.ofReal_div_of_pos hdβ,
      ← ENNReal.ofReal_mul hC₀]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ = d ^ (β - α) * (_ / d ^ β) := divide_rpow_lower_exponent hd
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp (div_nonneg dist_nonneg hdβ.le)
  unfold holderEDist
  rw [mul_add]
  exact add_le_add hjet hinc

private noncomputable def lowerHolderProfile (hL : 0 < L) (hαβ : α ≤ β)
    (f : HolderProfile L k β) : HolderProfile L k α :=
  ⟨f.val, f.property.1,
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.property.2)
      (holderEDist_le_of_exponent_le hL hαβ f.val 0)⟩

private theorem lowerHolderProfile_val (hL : 0 < L) (hαβ : α ≤ β)
    (f : HolderProfile L k β) :
    (lowerHolderProfile hL hαβ f).val = f.val := by
  unfold lowerHolderProfile
  rfl

private theorem holderEDist_toReal_le_of_exponent_le (hL : 0 < L) (hαβ : α ≤ β)
    (f g : AddCircle L → ℝ) (hfinite : holderEDist L k β f g ≠ ⊤) :
    (holderEDist L k α f g).toReal ≤
      holderExponentFactor L α β * (holderEDist L k β f g).toReal := by
  have hC : 0 ≤ holderExponentFactor L α β :=
    zero_le_one.trans (one_le_holderExponentFactor hαβ)
  have hb := holderEDist_le_of_exponent_le (k := k) hL hαβ f g
  have hfinite' : ENNReal.ofReal (holderExponentFactor L α β) *
      holderEDist L k β f g ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfinite
  rw [← ENNReal.toReal_ofReal hC, ← ENNReal.toReal_mul]
  exact ENNReal.toReal_mono hfinite' hb

private theorem lowerHolderProfile_dist_le (hL : 0 < L) (hαβ : α ≤ β)
    (f g : HolderProfile L k β) :
    dist (lowerHolderProfile hL hαβ f) (lowerHolderProfile hL hαβ g) ≤
      holderExponentFactor L α β * dist f g := by
  rw [holderProfile_dist, holderProfile_dist, lowerHolderProfile_val, lowerHolderProfile_val]
  have hgf : holderEDist L k β 0 g.val ≠ ⊤ := by
    rw [holderEDist_comm]
    exact g.property.2
  have hfinite : holderEDist L k β f.val g.val ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨f.property.2, hgf⟩)
      (holderEDist_triangle f.val 0 g.val)
  exact holderEDist_toReal_le_of_exponent_le hL hαβ f.val g.val hfinite

private theorem mem_closure_lowerHolderProfile (hL : 0 < L) (hαβ : α ≤ β)
    (f : HolderProfile L k β) (hf : f ∈ closure (smoothHolderProfiles L k β)) :
    lowerHolderProfile hL hαβ f ∈ closure (smoothHolderProfiles L k α) := by
  rw [Metric.mem_closure_iff] at hf ⊢
  let C := holderExponentFactor L α β
  have hC : 0 < C := (show (0 : ℝ) < 1 from zero_lt_one).trans_le
    (one_le_holderExponentFactor hαβ)
  intro ε hε
  obtain ⟨g, hg, hb⟩ := hf (ε / C) (div_pos hε hC)
  refine ⟨lowerHolderProfile hL hαβ g, ?_, ?_⟩
  · change ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (lowerHolderProfile hL hαβ g).val)
    rw [lowerHolderProfile_val]
    exact hg
  calc
    _ ≤ C * dist f g := lowerHolderProfile_dist_le hL hαβ f g
    _ < C * (ε / C) := mul_lt_mul_of_pos_left hb hC
    _ = ε := by rw [mul_comm, div_mul_cancel₀ _ hC.ne']

private noncomputable def lowerLittleHolder (hL : 0 < L) (hαβ : α ≤ β)
    (f : LittleHolder L k β) : LittleHolder L k α :=
  ⟨lowerHolderProfile (k := k) hL hαβ f.val,
    mem_closure_lowerHolderProfile hL hαβ f.val f.property⟩

private theorem lowerLittleHolder_apply (hL : 0 < L) (hαβ : α ≤ β)
    (f : LittleHolder L k β) (z : AddCircle L) :
    lowerLittleHolder hL hαβ f z = f z := rfl

private noncomputable def lowerLittleHolderLinear (hL : 0 < L) (hαβ : α ≤ β) :
    LittleHolder L k β →ₗ[ℝ] LittleHolder L k α where
  toFun := lowerLittleHolder (k := k) hL hαβ
  map_add' f g := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    change lowerLittleHolder hL hαβ (f + g) z =
      (lowerLittleHolder hL hαβ f + lowerLittleHolder hL hαβ g) z
    simp only [littleHolder_add_apply, lowerLittleHolder_apply]
  map_smul' a f := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    change lowerLittleHolder hL hαβ (a • f) z = (a • lowerLittleHolder hL hαβ f) z
    simp only [littleHolder_smul_apply, lowerLittleHolder_apply]

private theorem lowerLittleHolderLinear_apply (hL : 0 < L) (hαβ : α ≤ β)
    (f : LittleHolder L k β) :
    lowerLittleHolderLinear hL hαβ f = lowerLittleHolder hL hαβ f := rfl

private theorem lowerLittleHolder_norm (hL : 0 < L) (hαβ : α ≤ β)
    (f : LittleHolder L k β) :
    ‖lowerLittleHolder hL hαβ f‖ = (holderEDist L k α f.val.val 0).toReal := by
  have hval : (lowerLittleHolder hL hαβ f).val.val = f.val.val :=
    funext (lowerLittleHolder_apply hL hαβ f)
  rw [littleHolder_norm, hval]

private theorem lowerLittleHolderLinear_norm_le (hL : 0 < L) (hαβ : α ≤ β)
    (f : LittleHolder L k β) :
    ‖lowerLittleHolderLinear hL hαβ f‖ ≤ holderExponentFactor L α β * ‖f‖ := by
  rw [lowerLittleHolderLinear_apply, lowerLittleHolder_norm, littleHolder_norm]
  exact holderEDist_toReal_le_of_exponent_le hL hαβ f.val.val 0 f.val.property.2

/-- View a little Hölder profile at a smaller exponent with the same derivative order. -/
noncomputable def littleHolderEmbedding (L : ℝ) (k : ℕ) {α β : ℝ}
    (hL : 0 < L) (hαβ : α ≤ β) : LittleHolder L k β →L[ℝ] LittleHolder L k α :=
  (lowerLittleHolderLinear hL hαβ).mkContinuous (holderExponentFactor L α β)
    (lowerLittleHolderLinear_norm_le hL hαβ)

@[simp] theorem littleHolderEmbedding_apply (hL : 0 < L) (hαβ : α ≤ β)
    (f : LittleHolder L k β) (z : AddCircle L) :
    littleHolderEmbedding L k hL hαβ f z = f z := by
  change (lowerLittleHolderLinear hL hαβ f) z = f z
  rw [lowerLittleHolderLinear_apply, lowerLittleHolder_apply]

theorem norm_littleHolderEmbedding_le (hL : 0 < L) (hαβ : α ≤ β) :
    ‖littleHolderEmbedding L k hL hαβ‖ ≤ holderExponentFactor L α β :=
  LinearMap.mkContinuous_norm_le _ (zero_le_one.trans (one_le_holderExponentFactor hαβ))
    (lowerLittleHolderLinear_norm_le hL hαβ)

end DropFormation
