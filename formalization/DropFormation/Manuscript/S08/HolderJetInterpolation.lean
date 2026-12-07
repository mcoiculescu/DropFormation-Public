import DropFormation.Definitions.LittleHolderEstimates

/-!
The interpolation estimate for the little Hölder continuation space in §8.4.
The uniform jet differences control large distances and the extra derivative
controls small distances.
-/

open scoped ENNReal

namespace DropFormation.Manuscript.S08.HolderJetInterpolation

variable {L α ε B ρ : ℝ} {k : ℕ}

/-- A derivative bound for a periodic lift gives a Lipschitz bound measured
in the quotient circle distance. -/
theorem periodic_norm_sub_le_mul_dist {u : ℝ → ℝ}
    (hu : Function.Periodic u L) (hDiff : Differentiable ℝ u)
    (hSlope : ∀ x, ‖deriv u x‖ ≤ B) (x y : ℝ) :
    ‖u x - u y‖ ≤ B * dist (x : AddCircle L) (y : AddCircle L) := by
  let n := round (L⁻¹ * (x - y))
  have hdist : dist (x : AddCircle L) (y : AddCircle L) = ‖x - (y + n • L)‖ := by
    rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, AddCircle.norm_eq, Real.norm_eq_abs]
    rw [zsmul_eq_mul, sub_add_eq_sub_sub]
  have hmean := Convex.norm_image_sub_le_of_norm_deriv_le
    (s := Set.univ) (f := u) (fun z _ => hDiff z) (fun z _ => hSlope z)
    convex_univ (Set.mem_univ (y + n • L)) (Set.mem_univ x)
  rw [hu.zsmul n y, ← hdist] at hmean
  exact hmean

/-- The jet differences through order `k` bound the uniform part of the
Hölder distance. A split at `ρ` bounds the Hölder seminorm using the order
`k+1` derivative difference at small distances. -/
theorem holderEDist_le_of_jet_interpolation {f g : AddCircle L → ℝ}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hf : ContDiff ℝ (k + 1 : ℕ) (liftCircle L f))
    (hg : ContDiff ℝ (k + 1 : ℕ) (liftCircle L g))
    (hjet : ∀ j ≤ k, ∀ x, |circleJet L j f x - circleJet L j g x| ≤ ε)
    (hnext : ∀ x, |circleJet L (k + 1) f x - circleJet L (k + 1) g x| ≤ B) :
    holderEDist L k α f g ≤
      ENNReal.ofReal (((k : ℝ) + 1) * ε + B * ρ ^ (1 - α) + 2 * ε / ρ ^ α) := by
  let u := fun x => circleJet L k f x - circleJet L k g x
  have hu : Function.Periodic u L := by
    intro x
    dsimp only [u]
    rw [circleJet_periodic, circleJet_periodic]
  have hk : (k : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by
    exact_mod_cast Nat.lt_succ_self k
  have hfk : Differentiable ℝ (circleJet L k f) :=
    hf.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hgk : Differentiable ℝ (circleJet L k g) :=
    hg.differentiable_iteratedDeriv k (by exact_mod_cast hk)
  have hSlope (x : ℝ) : ‖deriv u x‖ ≤ B := by
    dsimp only [u]
    rw [deriv_fun_sub (hfk x) (hgk x)]
    change ‖deriv (iteratedDeriv k (liftCircle L f)) x -
      deriv (iteratedDeriv k (liftCircle L g)) x‖ ≤ B
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ, Real.norm_eq_abs]
    exact hnext x
  have hsup : holderJetEDist L k f g ≤ ENNReal.ofReal (((k : ℝ) + 1) * ε) := by
    unfold holderJetEDist
    calc
      _ ≤ ∑ _j ∈ Finset.range (k + 1), ENNReal.ofReal ε := by
        apply Finset.sum_le_sum
        intro j hj
        apply iSup_le
        intro x
        rw [edist_dist, Real.dist_eq]
        exact ENNReal.ofReal_le_ofReal (hjet j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x)
      _ = _ := by
        rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => hε)]
        simp [nsmul_eq_mul]
  let small := B * ρ ^ (1 - α)
  let large := 2 * ε / ρ ^ α
  have hsmall_nonneg : 0 ≤ small := mul_nonneg hB (Real.rpow_nonneg hρ.le _)
  have hlarge_nonneg : 0 ≤ large :=
    div_nonneg (mul_nonneg (by norm_num) hε) (Real.rpow_nonneg hρ.le _)
  have hseminorm : holderIncrementEDist L k α f g ≤ ENNReal.ofReal (small + large) := by
    unfold holderIncrementEDist
    apply iSup_le
    intro x
    apply iSup_le
    intro y
    split_ifs with hxy
    · exact zero_le
    let d := dist (x : AddCircle L) (y : AddCircle L)
    have hd : 0 < d := dist_pos.mpr hxy
    have hpow : 0 < d ^ α := Real.rpow_pos_of_pos hd _
    rw [edist_dist, Real.dist_eq, ← ENNReal.ofReal_div_of_pos hpow]
    apply ENNReal.ofReal_le_ofReal
    apply (div_le_iff₀ hpow).2
    change |(circleJet L k f x - circleJet L k f y) -
      (circleJet L k g x - circleJet L k g y)| ≤ (small + large) * d ^ α
    rw [show (circleJet L k f x - circleJet L k f y) -
        (circleJet L k g x - circleJet L k g y) = u x - u y by
      dsimp only [u]
      abel]
    by_cases hsmall : d ≤ ρ
    · have hfactor : d ^ (1 - α) * d ^ α = d := by
        rw [← Real.rpow_add hd, sub_add_cancel, Real.rpow_one]
      have hinc := periodic_norm_sub_le_mul_dist hu (hfk.sub hgk) hSlope x y
      rw [Real.norm_eq_abs] at hinc
      calc
        |u x - u y| ≤ B * d := hinc
        _ = (B * d ^ (1 - α)) * d ^ α := by rw [mul_assoc, hfactor]
        _ ≤ small * d ^ α := by
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow hd.le hsmall (sub_nonneg.mpr hα₁)) hB) hpow.le
        _ ≤ (small + large) * d ^ α :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hlarge_nonneg) hpow.le
    · have hlarge : ρ ^ α ≤ d ^ α :=
        Real.rpow_le_rpow hρ.le (le_of_lt (lt_of_not_ge hsmall)) hα₀
      calc
        |u x - u y| ≤ |u x| + |u y| := by
          simpa only [Real.norm_eq_abs] using norm_sub_le (u x) (u y)
        _ ≤ ε + ε := add_le_add (hjet k le_rfl x) (hjet k le_rfl y)
        _ = large * ρ ^ α := by
          dsimp only [large]
          rw [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hρ α).ne']
          ring
        _ ≤ large * d ^ α := mul_le_mul_of_nonneg_left hlarge hlarge_nonneg
        _ ≤ (small + large) * d ^ α :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hsmall_nonneg) hpow.le
  calc
    holderEDist L k α f g ≤
        ENNReal.ofReal (((k : ℝ) + 1) * ε) + ENNReal.ofReal (small + large) :=
      add_le_add hsup hseminorm
    _ = _ := by
      rw [← ENNReal.ofReal_add (mul_nonneg (by positivity) hε)
        (add_nonneg hsmall_nonneg hlarge_nonneg), ← add_assoc]

/-- The small and large distance estimate in the metric of the little Hölder
space. -/
theorem dist_le_of_jet_interpolation {f g : LittleHolder L k α}
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hε : 0 ≤ ε) (hB : 0 ≤ B) (hρ : 0 < ρ)
    (hf : ContDiff ℝ (k + 1 : ℕ) (liftCircle L f))
    (hg : ContDiff ℝ (k + 1 : ℕ) (liftCircle L g))
    (hjet : ∀ j ≤ k, ∀ x, |circleJet L j f x - circleJet L j g x| ≤ ε)
    (hnext : ∀ x, |circleJet L (k + 1) f x - circleJet L (k + 1) g x| ≤ B) :
    dist f g ≤ ((k : ℝ) + 1) * ε + B * ρ ^ (1 - α) + 2 * ε / ρ ^ α := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← edist_dist, littleHolder_edist]
  exact holderEDist_le_of_jet_interpolation hα₀ hα₁ hε hB hρ hf hg hjet hnext

end DropFormation.Manuscript.S08.HolderJetInterpolation
