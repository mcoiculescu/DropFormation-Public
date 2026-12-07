import DropFormation.Manuscript.S08.BootstrapContinuationFamilies
import DropFormation.Manuscript.S08.BootstrapContinuationNeck
import DropFormation.Manuscript.S08.BootstrapContinuationPair
import DropFormation.Manuscript.S08.BootstrapContinuationPeriod
import DropFormation.Manuscript.S08.BootstrapContinuationScalar

/-!
# Simultaneous continuation of the §8 bounds

The whole-period labels, signed neck parameters, finite jet orders and
ordered pairs are compact constraint families. Proposition 8.1 supplies
strict improvement on a weak prefix, and the positive chart endpoint
supplies the geometry and continuity at which the improvement is applied.
-/

open Filter Set
open scoped Topology

namespace DropFormation.Manuscript.S08.BootstrapContinuationAssembly

open BootstrapContinuation BootstrapContinuationFamilies BootstrapContinuationNeck BootstrapContinuationPair
  BootstrapContinuationPeriod BootstrapContinuationScalar

/-- The scalar, neck and whole-period targets in §8. -/
structure Parameters where
  ηp : ℝ
  μ : ℝ
  η₀ : ℝ
  εM : ℝ
  κT : ℝ
  γ₀ : ℝ
  a₀ : ℝ
  Λbar : ℝ
  cutoff : ℝ
  radius : ℝ
  V : ℝ
  xStar : ℝ
  ε : ℝ
  δ : ℝ
  B : ℝ
  pairTarget : ℝ

/-- Physical fields of the bootstrap and the derivatives of the two neck charts. -/
structure Fields (X : Type*) where
  σ : ℝ → ℝ
  p : ℝ → ℝ
  e : ℝ → X → ℝ
  M₁ : ℝ → ℝ
  H : ℝ → X → ℝ
  a : ℝ → ℕ → X → ℝ
  left : ℝ → ℝ
  right : ℝ → ℝ
  Sjet : ℕ → ℝ × ℝ → ℝ
  Xjet : ℕ → ℝ × ℝ → ℝ

noncomputable section

/-- The largest absolute signed coordinate is the larger absolute endpoint. -/
def Fields.Λhat {X : Type*} (C : Fields X) (t : ℝ) : ℝ :=
  max |C.left t| |C.right t|

theorem continuousOn_Λhat {X : Type*} {C : Fields X} {D : Set ℝ}
    (hLeft : ContinuousOn C.left D) (hRight : ContinuousOn C.right D) :
    ContinuousOn C.Λhat D :=
  continuous_max.comp_continuousOn' (hLeft.abs.prodMk hRight.abs)

theorem isGreatest_Λhat {X : Type*} {C : Fields X} {t : ℝ}
    (hOrder : C.left t ≤ C.right t) :
    IsGreatest (abs '' Icc (C.left t) (C.right t)) (C.Λhat t) :=
  BootstrapContinuationChart.isGreatest_abs_image_Icc hOrder

def pairExcess {X : Type*} [MetricSpace X] (P : Parameters) (C : Fields X)
    (t : ℝ) (z : X × X) : ℝ :=
  naturalPairQuotient P.ε (9 / 2) (4 * (3 - P.δ) - P.δ / 2) (1 / 2)
      (C.H t) (C.a t 4) z.1 z.2 - 2 * P.pairTarget

/-- The four families of provisional inequalities with a common comparison.
The pair family uses the quotient with its continuous diagonal value. -/
def Bounds {X : Type*} [MetricSpace X] (compare : ℝ → ℝ → Prop)
    (P : Parameters) (C : Fields X) (t : ℝ) : Prop :=
  ScalarBounds compare P.ηp P.μ P.η₀ P.εM P.κT P.γ₀ P.a₀ P.Λbar
      C.σ C.p C.e C.Λhat C.M₁ univ t ∧
    NeckBounds compare C.left C.right (C.Sjet 1) C.Sjet C.Xjet P.V P.xStar P.cutoff P.radius t ∧
    (∀ j ∈ Icc (1 : ℕ) 4, ∀ s, compare |C.a t j s| (2 * P.B * P.ε ^ j)) ∧
    ∀ x y, compare
      (naturalPairQuotient P.ε (9 / 2) (4 * (3 - P.δ) - P.δ / 2) (1 / 2)
        (C.H t) (C.a t 4) x y) (2 * P.pairTarget)

/-- Strict improvement of the four families on each closed weak prefix
excludes a first exit before the positive lifespan endpoint. -/
theorem result {X : Type*} [MetricSpace X] [CompactSpace X] [Nonempty X]
    {T : WithTop ℝ} (P : Parameters) (C : Fields X) {Regular : ℝ → Prop}
    (hInitial : Regular 0 ∧ Bounds (· < ·) P C 0)
    (hRecover : ∀ t ∈ lifespan T, 0 < t →
      (∀ u ∈ Ico 0 t, Regular u ∧ Bounds (· < ·) P C u) → Regular t)
    (hRegOpen : ∀ t ∈ lifespan T, Regular t → ∀ᶠ u in 𝓝[lifespan T] t, Regular u)
    (hCover : ∀ t, Regular t → C.left t ≤ -P.cutoff ∧ -P.cutoff ≤ P.cutoff ∧
      P.cutoff ≤ C.right t)
    (hRadius : 0 ≤ P.radius)
    (hScalar : ∀ t ∈ lifespan T, Regular t → ∀ s : X,
      ContinuousWithinAt (fun z : ℝ × X =>
        scalarResidual P.ηp P.μ P.η₀ P.εM P.κT P.γ₀ P.a₀ P.Λbar
          C.σ C.p C.e C.Λhat C.M₁ z.1 z.2) (lifespan T ×ˢ univ) (t, s))
    (hNeck : ∀ t ∈ lifespan T, Regular t → ∀ u ∈ Icc (0 : ℝ) 1,
      ContinuousWithinAt (fun z : ℝ × ℝ =>
        neckResidual C.left C.right (C.Sjet 1) C.Sjet C.Xjet P.V P.xStar P.cutoff P.radius z.1 z.2)
        (lifespan T ×ˢ Icc 0 1) (t, u))
    (hJet : ∀ t ∈ lifespan T, Regular t → ∀ s : Fin 4 × X,
      ContinuousWithinAt (fun z : ℝ × (Fin 4 × X) => jetResidual C.a P.B P.ε z.1 z.2)
        (lifespan T ×ˢ univ) (t, s))
    (hPair : ∀ t ∈ lifespan T, Regular t → ∀ s : X × X,
      ContinuousWithinAt (fun z : ℝ × (X × X) => pairExcess P C z.1 z.2)
        (lifespan T ×ˢ univ) (t, s))
    (hImprove : ∀ t ∈ lifespan T, 0 < t →
      (∀ u ∈ Icc 0 t, Regular u ∧ Bounds (· ≤ ·) P C u) → Bounds (· < ·) P C t) :
    ∀ t ∈ lifespan T, Regular t ∧ Bounds (· < ·) P C t := by
  let K₁ : Set X := univ
  let K₂ : Set ℝ := Icc 0 1
  let K₃ : Set (Fin 4 × X) := univ
  let K₄ : Set (X × X) := univ
  let K₃₄ : Set ((Fin 4 × X) ⊕ (X × X)) := Sum.inl '' K₃ ∪ Sum.inr '' K₄
  let K₂₃₄ : Set (ℝ ⊕ ((Fin 4 × X) ⊕ (X × X))) := Sum.inl '' K₂ ∪ Sum.inr '' K₃₄
  let K : Set (X ⊕ (ℝ ⊕ ((Fin 4 × X) ⊕ (X × X)))) := Sum.inl '' K₁ ∪ Sum.inr '' K₂₃₄
  let F₁ := scalarResidual P.ηp P.μ P.η₀ P.εM P.κT P.γ₀ P.a₀ P.Λbar
    C.σ C.p C.e C.Λhat C.M₁
  let F₂ := neckResidual C.left C.right (C.Sjet 1) C.Sjet C.Xjet P.V P.xStar P.cutoff P.radius
  let F₃ := jetResidual C.a P.B P.ε
  let F₄ := pairExcess P C
  let F₃₄ t := Sum.elim (F₃ t) (F₄ t)
  let F₂₃₄ t := Sum.elim (F₂ t) (F₃₄ t)
  let F t := Sum.elim (F₁ t) (F₂₃₄ t)
  have hK₃ : K₃ = (univ : Set (Fin 4)) ×ˢ (univ : Set X) := by simp [K₃]
  have hSplit (g : ℝ → Prop) (t : ℝ) : (∀ z ∈ K, g (F t z)) ↔
      (∀ z ∈ K₁, g (F₁ t z)) ∧ (∀ z ∈ K₂, g (F₂ t z)) ∧
      (∀ z ∈ K₃, g (F₃ t z)) ∧ (∀ z ∈ K₄, g (F₄ t z)) := by
    rw [show (∀ z ∈ K, g (F t z)) ↔ _ from
      sum_constraint_forall_iff (K := K₁) (J := K₂₃₄) (F := F₁) (G := F₂₃₄) (P := g) (u := t)]
    rw [show (∀ z ∈ K₂₃₄, g (F₂₃₄ t z)) ↔ _ from
      sum_constraint_forall_iff (K := K₂) (J := K₃₄) (F := F₂) (G := F₃₄) (P := g) (u := t)]
    rw [show (∀ z ∈ K₃₄, g (F₃₄ t z)) ↔ _ from
      sum_constraint_forall_iff (K := K₃) (J := K₄) (F := F₃) (G := F₄) (P := g) (u := t)]
  have hWeak (t : ℝ) (ht : Regular t) : (∀ z ∈ K, F t z ≤ 0) ↔ Bounds (· ≤ ·) P C t := by
    rw [hSplit (· ≤ 0), hK₃, Bounds]
    rw [show (∀ z ∈ K₁, F₁ t z ≤ 0) ↔ _ from
      all_scalarResidual_le_zero_iff (show K₁.Nonempty from univ_nonempty)]
    rw [show (∀ z ∈ K₂, F₂ t z ≤ 0) ↔ _ from
      forall_neckResidual_le_zero_iff (hCover t ht) hRadius]
    rw [show (∀ z ∈ (univ : Set (Fin 4)) ×ˢ (univ : Set X), F₃ t z ≤ 0) ↔ _ from
      forall_jetResidual_le_zero_iff (K := univ) (a := C.a) (B := P.B) (ε := P.ε) (t := t)]
    simp only [K₁, mem_univ, forall_const, F₄, K₄, Prod.forall, pairExcess, sub_nonpos]
  have hStrict (t : ℝ) (ht : Regular t) : (∀ z ∈ K, F t z < 0) ↔ Bounds (· < ·) P C t := by
    rw [hSplit (· < 0), hK₃, Bounds]
    rw [show (∀ z ∈ K₁, F₁ t z < 0) ↔ _ from
      all_scalarResidual_lt_zero_iff (show K₁.Nonempty from univ_nonempty)]
    rw [show (∀ z ∈ K₂, F₂ t z < 0) ↔ _ from
      forall_neckResidual_lt_zero_iff (hCover t ht) hRadius]
    rw [show (∀ z ∈ (univ : Set (Fin 4)) ×ˢ (univ : Set X), F₃ t z < 0) ↔ _ from
      forall_jetResidual_lt_zero_iff (K := univ) (a := C.a) (B := P.B) (ε := P.ε) (t := t)]
    simp only [K₁, mem_univ, forall_const, F₄, K₄, Prod.forall, pairExcess, sub_neg]
  have hCompact : IsCompact K := isCompact_sum_constraints isCompact_univ
    (isCompact_sum_constraints isCompact_Icc
      (isCompact_sum_constraints isCompact_univ isCompact_univ))
  have hJoint (t : ℝ) (ht : t ∈ lifespan T) (hReg : Regular t) : ∀ k ∈ K,
      ContinuousWithinAt (fun z : ℝ × _ => F z.1 z.2) (lifespan T ×ˢ K) (t, k) :=
    continuousWithinAt_sum_constraints (fun s _ => hScalar t ht hReg s)
      (continuousWithinAt_sum_constraints (hNeck t ht hReg)
        (continuousWithinAt_sum_constraints (fun s _ => hJet t ht hReg s)
          (fun s _ => hPair t ht hReg s)))
  have hAll := compact_family_closes (F := F) hCompact
    ⟨hInitial.1, (hStrict 0 hInitial.1).mpr hInitial.2⟩
    (fun t ht hPos hBefore => hRecover t ht hPos fun u hu =>
      ⟨(hBefore u hu).1, (hStrict u (hBefore u hu).1).mp (hBefore u hu).2⟩)
    hRegOpen hJoint
    (fun t ht hPos hBefore => (hStrict t (hBefore t ⟨ht.1, le_rfl⟩).1).mpr
      (hImprove t ht hPos fun u hu =>
        ⟨(hBefore u hu).1, (hWeak u (hBefore u hu).1).mp (hBefore u hu).2⟩))
  exact fun t ht => ⟨(hAll t ht).1, (hStrict t (hAll t ht).1).mp (hAll t ht).2⟩

end

end DropFormation.Manuscript.S08.BootstrapContinuationAssembly
