import DropFormation.Definitions.PeriodicSobolevEmbedding

/-!
# Smooth profiles in periodic Sobolev spaces

The smooth periodic model in Proposition F.1 is admissible at every real
Sobolev order. Integration by parts on a full period relates each nonzero
Fourier coefficient to those of the derivatives. Parseval then controls
the weighted coefficient sum by two unweighted square sums.
-/

namespace DropFormation.PeriodicSobolev

open AddCircle MeasureTheory

noncomputable section

variable {L : ℝ} [Fact (0 < L)]

private def complexContinuous (f : C(AddCircle L, ℝ)) : C(AddCircle L, ℂ) :=
  ⟨fun x => (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩

private def realJet (f : C(AddCircle L, ℝ))
    (h : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f)) (j : ℕ) : C(AddCircle L, ℝ) :=
  ⟨(circleJet_periodic L j f).lift,
    continuous_quot_lift _ (h.continuous_iteratedDeriv j (by simp))⟩

omit [Fact (0 < L)] in
private theorem realJet_coe (f : C(AddCircle L, ℝ))
    (h : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f)) (j : ℕ) (x : ℝ) :
    realJet f h j (x : AddCircle L) = circleJet L j f x := rfl

private theorem fourierCoeffOn_lift_eq (f : C(AddCircle L, ℂ)) (n : ℤ) :
    fourierCoeffOn (Fact.out : 0 < L) (liftCircle L f) n = fourierCoeff f n := by
  rw [fourierCoeffOn_eq_integral, fourierCoeff_eq_intervalIntegral f n 0]
  simp only [fourier_coe_apply, sub_zero, zero_add, liftCircle]

private theorem fourierCoeff_of_deriv (f g : C(AddCircle L, ℂ)) {n : ℤ} (hn : n ≠ 0)
    (hderiv : ∀ x : ℝ, HasDerivAt (liftCircle L f) (g (x : AddCircle L)) x) :
    fourierCoeff g n = ((circleFrequency L n : ℂ) * Complex.I) * fourierCoeff f n := by
  have hL : 0 < L := Fact.out
  have hcont : Continuous (liftCircle L g) := g.continuous.comp (AddCircle.continuous_mk' L)
  have hparts := fourierCoeffOn_of_hasDerivAt (f' := liftCircle L g) hL hn (fun x _ => hderiv x)
    (hcont.intervalIntegrable 0 L)
  change fourierCoeffOn hL (liftCircle L f) n = 1 / (-2 * Real.pi * Complex.I * (n : ℂ)) *
    (fourier (-n) ((0 : ℝ) : AddCircle (L - 0)) * (liftCircle L f L - liftCircle L f 0) -
      ((L : ℂ) - (0 : ℂ)) * fourierCoeffOn hL (liftCircle L g) n) at hparts
  rw [fourierCoeffOn_lift_eq, fourierCoeffOn_lift_eq] at hparts
  simp only [sub_zero, liftCircle, coe_period, coe_zero, sub_self, mul_zero, zero_sub] at hparts
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  unfold circleFrequency
  push_cast
  field_simp [hL']
  field_simp [hπ, hI, hn'] at hparts
  linear_combination -hparts

private theorem fourierCoeff_complexJet (f : C(AddCircle L, ℝ))
    (h : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f)) {n : ℤ} (hn : n ≠ 0) (j : ℕ) :
    fourierCoeff (complexContinuous (realJet f h j)) n =
      ((circleFrequency L n : ℂ) * Complex.I) ^ j * fourierCoeff (complexContinuous f) n := by
  induction j with
  | zero =>
    have hj : realJet f h 0 = f := by
      ext x
      induction x using Quotient.inductionOn with
      | _ x => simp [realJet_coe, circleJet, liftCircle]
    rw [hj, pow_zero, one_mul]
  | succ j ih =>
    have hderiv : ∀ x : ℝ, HasDerivAt (liftCircle L (complexContinuous (realJet f h j)))
        ((complexContinuous (realJet f h (j + 1))) (x : AddCircle L)) x := by
      intro x
      have hlift : liftCircle L (complexContinuous (realJet f h j)) =
          Complex.ofRealCLM ∘ circleJet L j f := rfl
      rw [hlift]
      have hg : Differentiable ℝ (circleJet L j f) :=
        h.differentiable_iteratedDeriv j (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j))
      have hx : complexContinuous (realJet f h (j + 1)) (x : AddCircle L) =
          Complex.ofRealCLM (deriv (circleJet L j f) x) := by
        change ((circleJet L (j + 1) f x : ℝ) : ℂ) = _
        rw [Complex.ofRealCLM_apply, circleJet, iteratedDeriv_succ]
        rfl
      rw [hx]
      exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt x (hg x).hasDerivAt
    rw [fourierCoeff_of_deriv _ _ hn hderiv, ih, pow_succ]
    ring

private theorem circleFourierCoeff_toLp_eq (f : C(AddCircle L, ℝ)) (n : ℤ) :
    circleFourierCoeff L (ContinuousMap.toLp 2 (@haarAddCircle L _) ℝ f) n =
      fourierCoeff (complexContinuous f) n := by
  unfold circleFourierCoeff
  apply congrFun _ n
  apply fourierCoeff_congr_ae
  have hf : (ContinuousMap.toLp 2 (@haarAddCircle L _) ℝ f) =ᵐ[haarAddCircle] f :=
    ContinuousMap.coeFn_toLp _ _
  filter_upwards [hf, Complex.ofRealCLM.coeFn_compLp (ContinuousMap.toLp 2 (@haarAddCircle L _) ℝ f)]
    with x hx hc
  change (Complex.ofRealCLM.compLp (ContinuousMap.toLp 2 (@haarAddCircle L _) ℝ f)) x =
    complexContinuous f x
  rw [hc, hx]
  rfl

private theorem summable_sq_complexCoeff (f : C(AddCircle L, ℂ)) :
    Summable (fun n : ℤ => ‖fourierCoeff f n‖ ^ (2 : ℕ)) := by
  simpa only [fourierCoeff_toLp] using
    (hasSum_sq_fourierCoeff (ContinuousMap.toLp 2 (@haarAddCircle L _) ℂ f)).summable

private theorem norm_sq_weighted_smoothCoeff_le (s : ℝ)
    (f : C(AddCircle L, ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f))
    (m : ℕ) (hm : s ≤ m) (n : ℤ) :
    ‖circleSobolevWeight L s n • fourierCoeff (complexContinuous f) n‖ ^ (2 : ℕ) ≤
      2 ^ m * (‖fourierCoeff (complexContinuous f) n‖ ^ (2 : ℕ) +
        ‖fourierCoeff (complexContinuous (realJet f hf m)) n‖ ^ (2 : ℕ)) := by
  let v := circleFrequency L n
  let c := fourierCoeff (complexContinuous f) n
  have hbase : (1 : ℝ) ≤ 1 + v ^ 2 := by linarith [sq_nonneg v]
  have hweight : circleSobolevWeight L s n ^ (2 : ℕ) = (1 + v ^ 2) ^ s := by
    unfold circleSobolevWeight
    change ((1 + v ^ 2) ^ (s / 2)) ^ (2 : ℕ) = _
    rw [← Real.rpow_natCast, ← Real.rpow_mul (show (0 : ℝ) ≤ 1 + v ^ 2 by positivity)]
    norm_num
  rw [norm_smul, Real.norm_of_nonneg (circleSobolevWeight_pos L s n).le, mul_pow, hweight]
  change (1 + v ^ 2) ^ s * ‖c‖ ^ (2 : ℕ) ≤ _
  calc
    _ ≤ (1 + v ^ 2) ^ m * ‖c‖ ^ (2 : ℕ) := by
      rw [← Real.rpow_natCast (1 + v ^ 2) m]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hbase hm) (sq_nonneg _)
    _ ≤ _ := by
      by_cases hv : v ^ 2 ≤ 1
      · have hb : 1 + v ^ 2 ≤ 2 := by linarith
        calc
          _ ≤ (2 : ℝ) ^ m * ‖c‖ ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (sq_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sq_nonneg _)) (by positivity)
      · have hn : n ≠ 0 := by
          intro H
          exact hv (by simp [v, H, circleFrequency])
        have hb : 1 + v ^ 2 ≤ 2 * v ^ 2 := by linarith [lt_of_not_ge hv]
        have hjet : ‖fourierCoeff (complexContinuous (realJet f hf m)) n‖ ^ (2 : ℕ) =
            (v ^ 2) ^ m * ‖c‖ ^ (2 : ℕ) := by
          rw [fourierCoeff_complexJet f hf hn, norm_mul, norm_pow, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, Complex.norm_I, mul_one, mul_pow, ← pow_mul, Nat.mul_comm m 2,
            pow_mul, sq_abs]
        rw [hjet]
        calc
          _ ≤ (2 * v ^ 2) ^ m * ‖c‖ ^ (2 : ℕ) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _) (sq_nonneg _)
          _ = (2 : ℝ) ^ m * ((v ^ 2) ^ m * ‖c‖ ^ (2 : ℕ)) := by rw [mul_pow, mul_assoc]
          _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by positivity)

/-- A smooth periodic function represents an element of every real-order periodic Sobolev space. -/
def ofSmooth (s : ℝ) (f : C(AddCircle L, ℝ))
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f)) : PeriodicSobolev L s :=
  ⟨ContinuousMap.toLp 2 (@haarAddCircle L _) ℝ f, memℓp_gen (by
    obtain ⟨m, hm⟩ := exists_nat_ge s
    simp only [circleFourierCoeff_toLp_eq, ENNReal.toReal_ofNat, Real.rpow_ofNat]
    exact (((summable_sq_complexCoeff (complexContinuous f)).add
      (summable_sq_complexCoeff (complexContinuous (realJet f hf m)))).mul_left (2 ^ m)
      ).of_nonneg_of_le (fun _ => sq_nonneg _) (norm_sq_weighted_smoothCoeff_le s f hf m hm))⟩

@[simp] theorem toL2_ofSmooth (s : ℝ) (f : C(AddCircle L, ℝ))
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f)) :
    (ofSmooth s f hf).toL2 = ContinuousMap.toLp 2 (@haarAddCircle L _) ℝ f := rfl

/-- The canonical continuous representative recovers the original smooth profile. -/
theorem continuousProfile_ofSmooth {s : ℝ} (hs : 1 ≤ s) (f : C(AddCircle L, ℝ))
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f)) :
    (ofSmooth s f hf).continuousProfile = f := by
  apply (ContinuousMap.toLp_inj (p := 2) (μ := @haarAddCircle L _) (𝕜 := ℝ)).mp
  rw [continuousProfile_toL2 _ hs, toL2_ofSmooth]

end

end DropFormation.PeriodicSobolev
