import DropFormation.Manuscript.AppF.Prop01Model

/-!
# Eulerian jets of the model in Proposition F.1

Each list of derivative orders represents one product of label derivatives.
The Leibniz rule increments one order at a time. The change from normalized
label to axial coordinate adds two undifferentiated radius factors.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set Filter

private def differentiateWord : List ℕ → List (List ℕ)
  | [] => []
  | j :: tail => ((j + 1) :: tail) :: (differentiateWord tail).map (List.cons j)

private def differentiateWords (words : List (List ℕ)) : List (List ℕ) :=
  words.flatMap differentiateWord

private def graphDerivativeWords : ℕ → List (List ℕ)
  | 0 => [[0]]
  | j + 1 => (differentiateWords (graphDerivativeWords j)).map (fun word => 0 :: 0 :: word)

private def wordValue (f : ℝ → ℝ) (word : List ℕ) (x : ℝ) : ℝ :=
  (word.map fun j => iteratedDeriv j f x).prod

private def wordsValue (f : ℝ → ℝ) (words : List (List ℕ)) (x : ℝ) : ℝ :=
  (words.map fun word => wordValue f word x).sum

private theorem differentiateWord_spec {word term : List ℕ}
    (h : term ∈ differentiateWord word) : term.length = word.length ∧ term.sum = word.sum + 1 := by
  induction word generalizing term with
  | nil => simp [differentiateWord] at h
  | cons j tail ih =>
    simp only [differentiateWord, List.mem_cons, List.mem_map] at h
    rcases h with rfl | ⟨v, hv, rfl⟩
    · exact ⟨rfl, by simp only [List.sum_cons]; omega⟩
    · obtain ⟨hlen, hsum⟩ := ih hv
      simp only [List.length_cons, List.sum_cons]
      omega

private theorem graphDerivativeWords_spec {j : ℕ} {word : List ℕ}
    (h : word ∈ graphDerivativeWords j) : word.length = 2 * j + 1 ∧ word.sum = j := by
  induction j generalizing word with
  | zero =>
    simp only [graphDerivativeWords, List.mem_singleton] at h
    subst word
    simp
  | succ j ih =>
    simp only [graphDerivativeWords, differentiateWords, List.mem_map, List.mem_flatMap] at h
    obtain ⟨v, ⟨u, hu, hv⟩, rfl⟩ := h
    obtain ⟨huLen, huSum⟩ := ih hu
    obtain ⟨hvLen, hvSum⟩ := differentiateWord_spec hv
    simp only [List.length_cons, List.sum_cons]
    omega

private theorem wordsValue_prepend (f : ℝ → ℝ) (x : ℝ) (j : ℕ) (words : List (List ℕ)) :
    wordsValue f (words.map (List.cons j)) x = iteratedDeriv j f x * wordsValue f words x := by
  simp only [wordsValue, List.map_map, Function.comp_def, wordValue, List.map_cons, List.prod_cons,
    List.sum_map_mul_left]

private theorem wordsValue_differentiateWords (f : ℝ → ℝ) (x : ℝ) (words : List (List ℕ)) :
    wordsValue f (differentiateWords words) x =
      (words.map fun word => wordsValue f (differentiateWord word) x).sum := by
  induction words with
  | nil => rfl
  | cons word words ih =>
    change wordsValue f (differentiateWord word ++ differentiateWords words) x =
      wordsValue f (differentiateWord word) x +
        (words.map fun word => wordsValue f (differentiateWord word) x).sum
    rw [← ih]
    simp only [wordsValue, List.map_append, List.sum_append]

private theorem hasDerivAt_iteratedDeriv_succ {f : ℝ → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (j : ℕ) (x : ℝ) :
    HasDerivAt (iteratedDeriv j f) (iteratedDeriv (j + 1) f x) x := by
  rw [iteratedDeriv_succ]
  exact (hf.differentiable_iteratedDeriv j
    (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top j)) x).hasDerivAt

private theorem hasDerivAt_wordValue {f : ℝ → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (word : List ℕ) (x : ℝ) :
    HasDerivAt (wordValue f word) (wordsValue f (differentiateWord word) x) x := by
  induction word with
  | nil =>
    change HasDerivAt (fun _ : ℝ => 1) 0 x
    exact hasDerivAt_const x 1
  | cons j word ih =>
    have hProd := (hasDerivAt_iteratedDeriv_succ hf j x).mul ih
    have hSum : wordsValue f (differentiateWord (j :: word)) x =
        iteratedDeriv (j + 1) f x * wordValue f word x +
          iteratedDeriv j f x * wordsValue f (differentiateWord word) x := by
      change wordValue f ((j + 1) :: word) x +
        wordsValue f ((differentiateWord word).map (List.cons j)) x = _
      rw [wordsValue_prepend]
      rfl
    rw [hSum]
    exact hProd

private theorem hasDerivAt_wordsValue {f : ℝ → ℝ}
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (words : List (List ℕ)) (x : ℝ) :
    HasDerivAt (wordsValue f words) (wordsValue f (differentiateWords words) x) x := by
  induction words with
  | nil =>
    change HasDerivAt (fun _ : ℝ => 0) 0 x
    exact hasDerivAt_const x 0
  | cons word words ih =>
    rw [wordsValue_differentiateWords] at ih ⊢
    exact (hasDerivAt_wordValue hf word x).add ih

private theorem wordsValue_graphDerivativeWords_succ (f : ℝ → ℝ) (x : ℝ) (j : ℕ) :
    wordsValue f (graphDerivativeWords (j + 1)) x =
      f x ^ 2 * wordsValue f (differentiateWords (graphDerivativeWords j)) x := by
  let words := differentiateWords (graphDerivativeWords j)
  have hMap : words.map (fun word => 0 :: 0 :: word) =
      (words.map (List.cons 0)).map (List.cons 0) := by
    simp only [List.map_map, Function.comp_def]
  rw [graphDerivativeWords]
  change wordsValue f (words.map (fun word => 0 :: 0 :: word)) x = _
  rw [hMap]
  rw [wordsValue_prepend, wordsValue_prepend, iteratedDeriv_zero, pow_two, mul_assoc]

/-- Leibniz expansion after pulling an Eulerian derivative back to the normalized volume label. -/
private theorem iteratedDeriv_graphLift_axialCoordinate {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x)
    (hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle 1 G)) (j : ℕ) (x : ℝ) :
    iteratedDeriv j (graphLift hL G hG) (axialCoordinate hL G hG x) =
      (volumePeriod L G)⁻¹ ^ j * wordsValue (liftCircle 1 G) (graphDerivativeWords j) x := by
  let g := liftCircle 1 G
  let S := volumePeriod L G
  let z := axialCoordinate hL G hG
  let h := graphLift hL G hG
  have hHSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) h := contDiff_graphLift hL G hG hSmooth
  have hS : S ≠ 0 := (volumePeriod_pos hL G hG).ne'
  induction j generalizing x with
  | zero =>
    simp only [iteratedDeriv_zero, pow_zero, one_mul, graphDerivativeWords, wordsValue, wordValue,
      List.map_cons, List.map_nil, List.sum_cons, List.prod_cons, List.sum_nil, List.prod_nil,
      mul_one, add_zero]
    exact graphLift_axialCoordinate hL G hG x
  | succ j ih =>
    have hZ : HasDerivAt z (S * inverseSquare G x) x := hasDerivAt_axialCoordinate hL G hG x
    have hOuter : HasDerivAt (iteratedDeriv j h) (iteratedDeriv (j + 1) h (z x)) (z x) :=
      hasDerivAt_iteratedDeriv_succ hHSmooth j (z x)
    have hComp : HasDerivAt (fun y => iteratedDeriv j h (z y))
        (iteratedDeriv (j + 1) h (z x) * (S * inverseSquare G x)) x := hOuter.comp x hZ
    have hP := (hasDerivAt_wordsValue hSmooth (graphDerivativeWords j) x).const_mul (S⁻¹ ^ j)
    have hFun : (fun y => iteratedDeriv j h (z y)) =
        fun y => S⁻¹ ^ j * wordsValue g (graphDerivativeWords j) y := funext ih
    rw [← hFun] at hP
    have hDerivative := hComp.deriv.symm.trans hP.deriv
    change iteratedDeriv (j + 1) h (z x) = S⁻¹ ^ (j + 1) * wordsValue g (graphDerivativeWords (j + 1)) x
    rw [wordsValue_graphDerivativeWords_succ]
    calc
      _ = (iteratedDeriv (j + 1) h (z x) * (S * inverseSquare G x)) *
          (S⁻¹ * g x ^ 2) := by
        have hg : g x ≠ 0 := (hG (x : AddCircle (1 : ℝ))).ne'
        have hCancel : (S * (g x)⁻¹ ^ 2) * (S⁻¹ * g x ^ 2) = 1 := by
          rw [mul_mul_mul_comm, mul_inv_cancel₀ hS, ← mul_pow, inv_mul_cancel₀ hg, one_pow, one_mul]
        change _ = (_ * (S * (g x)⁻¹ ^ 2)) * _
        rw [mul_assoc, hCancel, mul_one]
      _ = _ := by
        rw [hDerivative, pow_succ]
        ring

private theorem abs_wordValue_le {f : ℝ → ℝ} {x A W : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W)
    (word : List ℕ) (hDer : ∀ i ∈ word, |iteratedDeriv i f x| ≤ A * W ^ i) :
    |wordValue f word x| ≤ A ^ word.length * W ^ word.sum := by
  induction word with
  | nil => simp [wordValue]
  | cons i tail ih =>
    change |iteratedDeriv i f x * wordValue f tail x| ≤ _
    rw [abs_mul]
    calc
      _ ≤ (A * W ^ i) * (A ^ tail.length * W ^ tail.sum) :=
        mul_le_mul (hDer i (List.mem_cons_self ..))
          (ih fun j hj => hDer j (List.mem_cons_of_mem _ hj))
          (abs_nonneg _) (mul_nonneg hA (pow_nonneg hW _))
      _ = _ := by
        simp only [List.length_cons, List.sum_cons, pow_succ A, pow_add W]
        ring

private theorem abs_wordsValue_le {f : ℝ → ℝ} {x M : ℝ} (words : List (List ℕ))
    (hTerm : ∀ word ∈ words, |wordValue f word x| ≤ M) :
    |wordsValue f words x| ≤ (words.length : ℝ) * M := by
  induction words with
  | nil => simp [wordsValue]
  | cons word tail ih =>
    change |wordValue f word x + wordsValue f tail x| ≤ _
    calc
      _ ≤ |wordValue f word x| + |wordsValue f tail x| := abs_add_le _ _
      _ ≤ M + (tail.length : ℝ) * M :=
        add_le_add (hTerm word (List.mem_cons_self ..))
          (ih fun v hv => hTerm v (List.mem_cons_of_mem _ hv))
      _ = _ := by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring

/-- The scaled axial derivative in Proposition F.1, including the radius factor. -/
def scaledEulerianJet (h : ℝ → ℝ) (j : ℕ) (z : ℝ) : ℝ :=
  h z ^ (j - 1) * iteratedDeriv j h z

/-- The number of Leibniz terms times the common coefficient bound for each term. -/
def jetExpansionConstant (A : ℝ) (j : ℕ) : ℝ :=
  ((graphDerivativeWords j).length : ℝ) * A ^ (2 * j + 1)

/-- The label-coordinate bounds transfer to the scaled Eulerian derivative with
the radius power `(3 - δ) * j`. -/
theorem abs_scaledEulerianJet_graphLift_le {L : ℝ} (hL : 0 < L)
    (G : C(AddCircle (1 : ℝ), ℝ)) (hG : ∀ x, 0 < G x)
    (hSmooth : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle 1 G)) (δ : ℝ) (j : ℕ) (hj : 0 < j) (x : ℝ)
    {A : ℝ} (hA : 0 ≤ A)
    (hDer : ∀ i ≤ j, |iteratedDeriv i (liftCircle 1 G) x| ≤
      A * liftCircle 1 G x * ((liftCircle 1 G x ^ δ)⁻¹) ^ i) :
    |scaledEulerianJet (graphLift hL G hG) j (axialCoordinate hL G hG x)| ≤
      jetExpansionConstant A j *
        ((volumePeriod L G)⁻¹ * (liftCircle 1 G x) ^ (3 - δ)) ^ j := by
  let g := liftCircle 1 G
  let r := g x
  let S := volumePeriod L G
  let W := (r ^ δ)⁻¹
  have hr : 0 < r := hG (x : AddCircle (1 : ℝ))
  have hW : 0 ≤ W := inv_nonneg.mpr (Real.rpow_nonneg hr.le _)
  have hS : 0 < S := volumePeriod_pos hL G hG
  have hSum : |wordsValue g (graphDerivativeWords j) x| ≤
      ((graphDerivativeWords j).length : ℝ) * ((A * r) ^ (2 * j + 1) * W ^ j) := by
    apply abs_wordsValue_le
    intro word hw
    obtain ⟨hLength, hSum⟩ := graphDerivativeWords_spec hw
    have hTerm := abs_wordValue_le (mul_nonneg hA hr.le) hW word
      (fun i hi => hDer i ((List.single_le_sum (fun _ _ => Nat.zero_le _) i hi).trans_eq hSum))
    rw [hLength, hSum] at hTerm
    exact hTerm
  have hExp : r ^ (3 : ℕ) * W = r ^ (3 - δ) := by
    dsimp only [W]
    rw [← Real.rpow_natCast r 3, ← Real.rpow_neg hr.le, ← Real.rpow_add hr]
    norm_num [sub_eq_add_neg]
  have hCount : j - 1 + (2 * j + 1) = 3 * j := by omega
  rw [scaledEulerianJet, iteratedDeriv_graphLift_axialCoordinate hL G hG hSmooth,
    graphLift_axialCoordinate hL G hG, abs_mul, abs_mul,
    abs_of_nonneg (pow_nonneg hr.le _), abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hS.le) _)]
  change r ^ (j - 1) * (S⁻¹ ^ j * |wordsValue g (graphDerivativeWords j) x|) ≤ _
  calc
    _ ≤ r ^ (j - 1) * (S⁻¹ ^ j *
        (((graphDerivativeWords j).length : ℝ) * ((A * r) ^ (2 * j + 1) * W ^ j))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hSum (pow_nonneg (inv_nonneg.mpr hS.le) _))
        (pow_nonneg hr.le _)
    _ = jetExpansionConstant A j * ((S⁻¹ ^ j) * ((r ^ (j - 1) * r ^ (2 * j + 1)) * W ^ j)) := by
      rw [mul_pow]
      unfold jetExpansionConstant
      ring
    _ = _ := by
      rw [← pow_add, hCount, pow_mul _ 3 j, ← mul_pow, hExp, ← mul_pow]

end DropFormation.Manuscript.AppF.Prop01Model
