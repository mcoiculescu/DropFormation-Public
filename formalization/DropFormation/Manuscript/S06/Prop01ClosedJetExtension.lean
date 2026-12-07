import Mathlib.Analysis.Calculus.Taylor

/-!
# Ambient representatives of the closed-core jets

The endpoint Taylor polynomials extend a finite differentiability class on a
closed, nondegenerate interval to the line and preserve every prescribed jet.
-/

namespace DropFormation.Manuscript.S06.Prop01ClosedJetExtension

open Filter Set
open scoped Topology

noncomputable section

private def extendedJet (f : ℝ → ℝ) (n : ℕ) (a b : ℝ) (j : ℕ) (x : ℝ) : ℝ :=
  let s := Icc a b
  let F := iteratedDerivWithin j f s
  if x < a then taylorWithinEval F (n - j) s a x
  else if b < x then taylorWithinEval F (n - j) s b x
  else F x

private theorem extendedJet_eq_left {f : ℝ → ℝ} {n j : ℕ} {a b : ℝ} (hab : a < b) :
    EqOn (extendedJet f n a b j)
      (taylorWithinEval (iteratedDerivWithin j f (Icc a b)) (n - j) (Icc a b) a) (Iic a) := by
  intro x hx
  rcases lt_or_eq_of_le (show x ≤ a from hx) with h | rfl
  · simp only [extendedJet, ite_eq_left h]
  · simp only [extendedJet, lt_irrefl, not_lt_of_ge hab.le, ite_false, taylorWithinEval_self]

private theorem extendedJet_eq_middle {f : ℝ → ℝ} {n j : ℕ} {a b : ℝ} :
    EqOn (extendedJet f n a b j) (iteratedDerivWithin j f (Icc a b)) (Icc a b) := by
  intro x hx
  simp only [extendedJet, ite_eq_right (not_lt_of_ge hx.1), ite_eq_right (not_lt_of_ge hx.2)]

private theorem extendedJet_eq_right {f : ℝ → ℝ} {n j : ℕ} {a b : ℝ} (hab : a < b) :
    EqOn (extendedJet f n a b j)
      (taylorWithinEval (iteratedDerivWithin j f (Icc a b)) (n - j) (Icc a b) b) (Ici b) := by
  intro x hx
  rcases lt_or_eq_of_le (show b ≤ x from hx) with h | rfl
  · simp only [extendedJet, ite_eq_right (not_lt_of_ge (hab.trans h).le), ite_eq_left h]
  · simp only [extendedJet, not_lt_of_ge hab.le, lt_irrefl, ite_false, taylorWithinEval_self]

private theorem continuous_taylor_eval (F : ℝ → ℝ) (n : ℕ) (s : Set ℝ) (x₀ : ℝ) :
    Continuous (taylorWithinEval F n s x₀) := by
  cases n with
  | zero =>
    change Continuous (fun x => taylorWithinEval F 0 s x₀ x)
    simpa only [taylor_within_zero_eval] using (continuous_const : Continuous fun _ : ℝ => F x₀)
  | succ n =>
    exact continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_taylorWithinEval_succ (x₀ := x₀) (s := s) (x := x) F n).continuousAt

private theorem continuous_extendedJet {f : ℝ → ℝ} {n j : ℕ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hj : j ≤ n) : Continuous (extendedJet f n a b j) := by
  have hLeft : ContinuousOn (extendedJet f n a b j) (Iic a) :=
    (continuous_taylor_eval _ _ _ a).continuousOn.congr (extendedJet_eq_left hab)
  have hMid : ContinuousOn (extendedJet f n a b j) (Icc a b) :=
    (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab)).congr
      extendedJet_eq_middle
  have hRight : ContinuousOn (extendedJet f n a b j) (Ici b) :=
    (continuous_taylor_eval _ _ _ b).continuousOn.congr (extendedJet_eq_right hab)
  have hAll := (hLeft.union_of_isClosed hMid isClosed_Iic isClosed_Icc).union_of_isClosed hRight
    (isClosed_Iic.union isClosed_Icc) isClosed_Ici
  have hCover : Iic a ∪ Icc a b ∪ Ici b = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases ha : x ≤ a
    · exact Or.inl (Or.inl ha)
    by_cases hb : x ≤ b
    · exact Or.inl (Or.inr ⟨(lt_of_not_ge ha).le, hb⟩)
    · exact Or.inr (lt_of_not_ge hb).le
  rw [hCover, continuousOn_univ] at hAll
  exact hAll

private theorem hasDerivAt_of_three_pieces {u d : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hLeft : ∀ x ∈ Iic a, HasDerivWithinAt u (d x) (Iic a) x)
    (hMid : ∀ x ∈ Icc a b, HasDerivWithinAt u (d x) (Icc a b) x)
    (hRight : ∀ x ∈ Ici b, HasDerivWithinAt u (d x) (Ici b) x)
    (x : ℝ) : HasDerivAt u (d x) x := by
  rcases lt_trichotomy x a with ha | rfl | ha
  · exact (hLeft x ha.le).hasDerivAt (Iic_mem_nhds ha)
  · refine ((hLeft x self_mem_Iic).union (hMid x ⟨le_rfl, hab.le⟩)).hasDerivAt ?_
    refine mem_of_superset (Iio_mem_nhds hab) ?_
    intro y hy
    by_cases hya : y ≤ x
    · exact Or.inl hya
    · exact Or.inr ⟨(lt_of_not_ge hya).le, hy.le⟩
  · rcases lt_trichotomy x b with hb | rfl | hb
    · exact (hMid x ⟨ha.le, hb.le⟩).hasDerivAt (Icc_mem_nhds ha hb)
    · refine ((hMid x ⟨hab.le, le_rfl⟩).union (hRight x self_mem_Ici)).hasDerivAt ?_
      refine mem_of_superset (Ioi_mem_nhds hab) ?_
      intro y hy
      by_cases hyb : y ≤ x
      · exact Or.inl ⟨hy.le, hyb⟩
      · exact Or.inr (lt_of_not_ge hyb).le
    · exact (hRight x hb.le).hasDerivAt (Ici_mem_nhds hb)

private theorem hasDerivAt_taylor_jet {f : ℝ → ℝ} {n j : ℕ} {c x : ℝ} {s : Set ℝ}
    (hj : j < n) :
    HasDerivAt (taylorWithinEval (iteratedDerivWithin j f s) (n - j) s c)
      (taylorWithinEval (iteratedDerivWithin (j + 1) f s) (n - (j + 1)) s c x) x := by
  have hOrder : n - j = n - (j + 1) + 1 := by omega
  rw [hOrder, iteratedDerivWithin_succ]
  exact hasDerivAt_taylorWithinEval_succ (iteratedDerivWithin j f s) (n - (j + 1))

private theorem hasDerivAt_extendedJet {f : ℝ → ℝ} {n j : ℕ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ n f (Icc a b)) (hj : j < n) (x : ℝ) :
    HasDerivAt (extendedJet f n a b j) (extendedJet f n a b (j + 1) x) x := by
  apply hasDerivAt_of_three_pieces hab _ _ _ x
  · intro y hy
    have h := (hasDerivAt_taylor_jet (f := f) (c := a) (x := y) (s := Icc a b) hj).hasDerivWithinAt
      (s := Iic a)
    exact (h.congr_of_mem (extendedJet_eq_left hab) hy).congr_deriv
      ((extendedJet_eq_left (n := n) (j := j + 1) (f := f) hab hy).symm)
  · intro y hy
    have hDiff := hf.differentiableOn_iteratedDerivWithin (by exact_mod_cast hj) (uniqueDiffOn_Icc hab) y hy
    have h := hDiff.hasDerivWithinAt
    rw [← iteratedDerivWithin_succ] at h
    exact (h.congr_of_mem extendedJet_eq_middle hy).congr_deriv
      ((extendedJet_eq_middle (n := n) (j := j + 1) (f := f) hy).symm)
  · intro y hy
    have h := (hasDerivAt_taylor_jet (f := f) (c := b) (x := y) (s := Icc a b) hj).hasDerivWithinAt
      (s := Ici b)
    exact (h.congr_of_mem (extendedJet_eq_right hab) hy).congr_deriv
      ((extendedJet_eq_right (n := n) (j := j + 1) (f := f) hab hy).symm)

/-- Extend a finite `C^n` function on a closed interval while preserving its
values and all its within-interval derivatives of order at most `n`. -/
theorem exists_contDiff_extension_Icc {f : ℝ → ℝ} {n : ℕ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ n f (Icc a b)) :
    ∃ g : ℝ → ℝ, ContDiff ℝ n g ∧ EqOn g f (Icc a b) ∧
      ∀ j ≤ n, EqOn (iteratedDeriv j g) (iteratedDerivWithin j f (Icc a b)) (Icc a b) := by
  let g := extendedJet f n a b 0
  have hJet (j : ℕ) (hj : j ≤ n) : iteratedDeriv j g = extendedJet f n a b j := by
    induction j with
    | zero => rw [iteratedDeriv_zero]
    | succ j ih =>
      rw [iteratedDeriv_succ, ih (Nat.le_of_succ_le hj)]
      exact funext fun x => (hasDerivAt_extendedJet hab hf (Nat.lt_of_succ_le hj) x).deriv
  have hg : ContDiff ℝ n g := by
    refine contDiff_nat_iff_iteratedDeriv.mpr ⟨?_, ?_⟩
    · intro j hj
      rw [hJet j hj]
      exact continuous_extendedJet hab hf hj
    · intro j hj x
      rw [hJet j hj.le]
      exact (hasDerivAt_extendedJet hab hf hj x).differentiableAt
  refine ⟨g, hg, ?_, ?_⟩
  · intro x hx
    simpa only [g, iteratedDerivWithin_zero] using extendedJet_eq_middle (n := n) (j := 0) (f := f) hx
  · intro j hj x hx
    rw [hJet j hj]
    exact extendedJet_eq_middle hx

end

end DropFormation.Manuscript.S06.Prop01ClosedJetExtension
