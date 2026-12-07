import DropFormation.Manuscript.AppF.Lemma05LabelJets
import DropFormation.Manuscript.AppF.Prop01InitialLabelJets
import DropFormation.Manuscript.AppF.Prop01InitialPairModulus
import DropFormation.Manuscript.S08.BootstrapContinuation
import DropFormation.Manuscript.S08.BootstrapContinuationPair
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Instances.AddCircle.Real

/-!
# The fixed volume-label circle in Lemma F.5

Proposition 2.1 gives the fixed period and its inverse shift. The physical
fields descend to that same circle, and a locally uniform bound for the
label derivative of the fourth jet supplies continuity at the pair diagonal.
-/

namespace DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod

open Set Filter Function
open scoped Topology ContDiff
open DropFormation.Manuscript.S02.Prop01
open DropFormation.Manuscript.S02.Prop01Labels (labelPeriod labelPeriod_pos)
open DropFormation.Manuscript.S02.Prop01Balance (sectionFlux_periodic)
open DropFormation.Manuscript.AppF.Prop01Model (scaledEulerianJet)
open DropFormation.Manuscript.S08.BootstrapContinuationPair

noncomputable section

/-- The volume period is evaluated at the anchor time of Proposition 2.1. -/
def volumePeriod {L : ℝ} (h : ℝ → AddCircle L → ℝ) (t₀ : ℝ) : ℝ :=
  labelPeriod (fun z t => liftCircle L (h t) z) L t₀

theorem volumePeriod_pos {L : ℝ} (hL : 0 < L) {h : ℝ → AddCircle L → ℝ} {t₀ : ℝ}
    (hC : Continuous (liftCircle L (h t₀))) (hPos : ∀ z, 0 < h t₀ z) :
    0 < volumePeriod h t₀ :=
  labelPeriod_pos hL hC (fun z => hPos (z : AddCircle L))

def labelHeight {L : ℝ} (h : ℝ → AddCircle L → ℝ) (Z : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  liftCircle L (h t) (Z s t)

def labelError {L : ℝ} (η γ : ℝ) (h : ℝ → AddCircle L → ℝ) (u : ℝ → Velocity L)
    (p : ℝ → Pressure L) (Z : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  sectionError η γ h u p (Z s t) t

def labelRemainder {L : ℝ} (h : ℝ → AddCircle L → ℝ) (u : ℝ → Velocity L)
    (p : ℝ → Pressure L) (Z : ℝ → ℝ → ℝ) (t s : ℝ) : ℝ :=
  let g := liftCircle L (h t)
  let z := Z s t
  let T := tension 1 1 h u p t
  labelError 1 1 h u p Z t s -
    ((3 * g z + T) * g z * deriv (deriv g) z + (g z - 3 * T) * deriv g z ^ 2) / 4

def labelJet {L : ℝ} (h : ℝ → AddCircle L → ℝ) (Z : ℝ → ℝ → ℝ) (t : ℝ) (j : ℕ)
    (s : ℝ) : ℝ :=
  scaledEulerianJet (liftCircle L (h t)) j (Z s t)

theorem inverse_add_volumePeriod {L η γ : ℝ} {D : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ D t₀ h u p A Z)
    {t : ℝ} (ht : t ∈ D) (s : ℝ) : Z (s + volumePeriod h t₀) t = Z s t + L := by
  have hs : A (Z s t + L) t = s + volumePeriod h t₀ :=
    (hRed.labelShift (Z s t) t ht).trans
      (congrArg (fun x => x + volumePeriod h t₀) (hRed.inverseRight s t ht))
  rw [← hs]
  exact hRed.inverseLeft (Z s t + L) t ht

private theorem periodic_derivative {S : ℝ} {f : ℝ → ℝ} (hf : Periodic f S) :
    Periodic (deriv f) S := by
  intro x
  rw [← deriv_comp_add_const f S x, show (fun y => f (y + S)) = f from funext hf]

theorem labelHeight_periodic {L η γ : ℝ} {D : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ D t₀ h u p A Z)
    {t : ℝ} (ht : t ∈ D) : Periodic (labelHeight h Z t) (volumePeriod h t₀) := by
  intro s
  simp only [labelHeight, inverse_add_volumePeriod hRed ht s, liftCircle_periodic (h t) (Z s t)]

theorem labelError_periodic {L η γ : ℝ} {D : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ D t₀ h u p A Z)
    {t : ℝ} (ht : t ∈ D) : Periodic (labelError η γ h u p Z t) (volumePeriod h t₀) := by
  have hV : Periodic (fun z => meanVelocity (fun x τ => liftCircle L (h τ) x) (flux h u) z t) L := by
    intro z
    simp only [meanVelocity, flux, sectionFlux_periodic (h := h t) (u t) z,
      liftCircle_periodic (h t) z]
  have hF (z : ℝ) : force η γ h u p z t = force η γ h u p 0 t :=
    is_const_of_deriv_eq_zero (fun x => (hRed.forceBalance x t ht).differentiableAt)
      (fun x => (hRed.forceBalance x t ht).deriv) z 0
  intro s
  simp only [labelError, inverse_add_volumePeriod hRed ht s, sectionError, hF,
    liftCircle_periodic (h t) (Z s t), periodic_derivative hV (Z s t)]

theorem labelRemainder_periodic {L : ℝ} {D : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction 1 1 D t₀ h u p A Z)
    {t : ℝ} (ht : t ∈ D) : Periodic (labelRemainder h u p Z t) (volumePeriod h t₀) := by
  have hFirst := periodic_derivative (liftCircle_periodic (h t))
  have hSecond := periodic_derivative hFirst
  intro s
  simp only [labelRemainder, labelError_periodic hRed ht s, inverse_add_volumePeriod hRed ht s,
    liftCircle_periodic (h t) (Z s t), hFirst (Z s t), hSecond (Z s t)]

theorem labelJet_periodic {L η γ : ℝ} {D : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ D t₀ h u p A Z)
    {t : ℝ} (ht : t ∈ D) (j : ℕ) : Periodic (labelJet h Z t j) (volumePeriod h t₀) := by
  intro s
  simp only [labelJet, inverse_add_volumePeriod hRed ht s]
  change liftCircle L (h t) (Z s t + L) ^ (j - 1) * circleJet L j (h t) (Z s t + L) =
    liftCircle L (h t) (Z s t) ^ (j - 1) * circleJet L j (h t) (Z s t)
  rw [liftCircle_periodic (h t) (Z s t), circleJet_periodic L j (h t) (Z s t)]

/-- Through jet order nine, the physical axial jet composed with `Z`
has a jointly continuous label derivative. -/
theorem jointSpatialJets_labelJet {L : ℝ} {D : Set ℝ} {h : ℝ → AddCircle L → ℝ}
    {Z : ℝ → ℝ → ℝ} (hG : JointSpatialJets 10 (fun t : D => liftCircle L (h t)))
    (hZ : JointSpatialJets 1 (fun (t : D) s => Z s t))
    (hPos : ∀ t ∈ D, ∀ z, 0 < h t z) {j : ℕ} (hj : j ≤ 9) :
    JointSpatialJets 1 (fun (t : D) s => labelJet h Z t j s) := by
  have hD' : Continuous (fun q : D × ℝ => deriv (iteratedDeriv j (liftCircle L (h q.1))) q.2) := by
    simpa only [iteratedDeriv_succ] using hG.joint (j + 1) (by omega)
  have hD : JointSpatialJets 1 (fun t : D => iteratedDeriv j (liftCircle L (h t))) :=
    JointSpatialJets.of_deriv (hG.joint j (by omega))
      (fun t => (hG.slices t).differentiable_iteratedDeriv j
        (by exact_mod_cast (show j < 10 by omega))) (.zero hD')
  have hH := (hG.of_le (show 1 ≤ 10 by decide)).comp hZ
  simpa only [labelJet, scaledEulerianJet, Real.rpow_natCast] using
    (hH.rpow_const (fun t s => hPos t t.2 (Z s t : AddCircle L)) ((j - 1 : ℕ) : ℝ)).mul
      (hD.comp hZ)

/-- Spatial regularity of the normalized physical fields before descent. -/
theorem labelFields_jets {L : ℝ} {D : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction 1 1 D t₀ h u p A Z)
    (hPos : ∀ t ∈ D, ∀ z, 0 < h t z)
    (hG : JointSpatialJets 10 (fun t : D => liftCircle L (h t)))
    (hV : JointSpatialJets 9 (fun (t : D) z =>
      meanVelocity (fun x τ => liftCircle L (h τ) x) (flux h u) z t))
    (hT : Continuous (fun t : D => tension 1 1 h u p t)) :
    JointSpatialJets 10 (fun t : D => labelHeight h Z t) ∧
      JointSpatialJets 8 (fun t : D => labelError 1 1 h u p Z t) ∧
      JointSpatialJets 8 (fun t : D => labelRemainder h u p Z t) ∧
      ∀ j ≤ 9, JointSpatialJets 1 (fun t : D => labelJet h Z t j) := by
  obtain ⟨hZ, hH, _, hE, _, _⟩ := Lemma05LabelJets.labelEvolution_jets hRed zero_lt_one hPos hG hV hT
  exact ⟨hH, hE, Lemma05LabelJets.labelRemainder_jets hG (hZ.of_le (by decide)) hE hT,
    fun j hj => jointSpatialJets_labelJet hG (hZ.of_le (by decide)) hPos hj⟩

/-- A real lifted field on its evolution domain, descended to the fixed circle. -/
def circleField {D : Set ℝ} {S : ℝ} (f : ℝ → ℝ → ℝ)
    (hf : ∀ t ∈ D, Periodic (f t) S) (t : ℝ) (s : AddCircle S) : ℝ := by
  classical
  exact if ht : t ∈ D then (hf t ht).lift s else 0

@[simp] theorem circleField_coe {D : Set ℝ} {S : ℝ} (f : ℝ → ℝ → ℝ)
    (hf : ∀ t ∈ D, Periodic (f t) S) {t : ℝ} (ht : t ∈ D) (s : ℝ) :
    circleField f hf t (s : AddCircle S) = f t s := by
  simp only [circleField, dite_eq_left ht, Periodic.lift_coe]

theorem continuousOn_circleField {D : Set ℝ} {S : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ∀ t ∈ D, Periodic (f t) S)
    (hC : Continuous (fun q : D × ℝ => f q.1 q.2)) :
    ContinuousOn (fun q : ℝ × AddCircle S => circleField f hf q.1 q.2) (D ×ˢ univ) := by
  let π : ℝ → AddCircle S := fun x => (x : AddCircle S)
  have hπ : IsOpenQuotientMap π := QuotientAddGroup.isOpenQuotientMap_mk
  have hSub : Continuous (fun q : D × AddCircle S => circleField f hf q.1 q.2) := by
    let Q : D × AddCircle S → ℝ := fun q => circleField f hf q.1 q.2
    have hEq : Q ∘ Prod.map id π = (fun p : D × ℝ => f p.1 p.2) := by
      funext p
      exact circleField_coe f hf p.1.2 p.2
    have hQ : Continuous (Q ∘ Prod.map id π) := by
      rw [hEq]
      exact hC
    exact (IsOpenQuotientMap.id.prodMap hπ).continuous_comp_iff.mp hQ
  rw [continuousOn_iff_continuous_domRestrict]
  let ψ : (D ×ˢ (univ : Set (AddCircle S))) → D × AddCircle S :=
    fun q => (⟨q.1.1, q.2.1⟩, q.1.2)
  have hψ : Continuous ψ :=
    ((continuous_fst.comp continuous_subtype_val).subtype_mk _).prodMk
      (continuous_snd.comp continuous_subtype_val)
  exact hSub.comp hψ

private theorem circleField_abs_sub_le {D : Set ℝ} {S : ℝ} {f : ℝ → ℝ → ℝ}
    (hf : ∀ t ∈ D, Periodic (f t) S) {t K : ℝ} (ht : t ∈ D)
    (hD : Differentiable ℝ (f t)) (hK : ∀ s, |deriv (f t) s| ≤ K)
    (x y : AddCircle S) : |circleField f hf t x - circleField f hf t y| ≤ K * dist x y := by
  induction x using Quotient.inductionOn with
  | _ x =>
    induction y using Quotient.inductionOn with
    | _ y =>
      change |circleField f hf t (x : AddCircle S) - circleField f hf t (y : AddCircle S)| ≤
        K * dist (x : AddCircle S) (y : AddCircle S)
      simp only [circleField_coe f hf ht]
      obtain ⟨k, hk⟩ := AppF.exists_shortestPeriodShift S y x
      let x' := x - (k : ℝ) * S
      have hx' : f t x' = f t x := (hf t ht).sub_int_mul_eq k
      change |x' - y| = dist (y : AddCircle S) (x : AddCircle S) at hk
      have hLip := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
        (fun z _ => hD z) (fun z _ => by simpa only [Real.norm_eq_abs] using hK z)
        (mem_univ y) (mem_univ x')
      simpa only [Real.norm_eq_abs, hx', hk, dist_comm (y : AddCircle S) (x : AddCircle S)] using hLip

/-- Compactness of a fixed spatial period gives a locally uniform Lipschitz
bound in the circle distance. -/
theorem eventually_circleField_abs_sub_le {D : Set ℝ} {S : ℝ} [Fact (0 < S)] {f : ℝ → ℝ → ℝ}
    (hf : ∀ t ∈ D, Periodic (f t) S) (hJ : JointSpatialJets 1 (fun t : D => f t))
    {t : ℝ} (ht : t ∈ D) :
    ∃ K : ℝ, ∀ᶠ u in 𝓝[D] t, ∀ x y : AddCircle S,
      |circleField f hf u x - circleField f hf u y| ≤ K * dist x y := by
  let df := fun u : ℝ => deriv (f u)
  have hPer : ∀ u ∈ D, Periodic (df u) S := fun u hu => periodic_derivative (hf u hu)
  let a := circleField df hPer
  have ha : ContinuousOn (fun q : ℝ × AddCircle S => a q.1 q.2) (D ×ˢ univ) :=
    continuousOn_circleField hPer (by simpa only [df, iteratedDeriv_one] using hJ.joint 1 le_rfl)
  have hSlice : Continuous (fun s : AddCircle S => |a t s|) :=
    (continuousOn_univ.mp (ha.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hx => ⟨ht, hx⟩))).abs
  obtain ⟨B, hB⟩ := (isCompact_range hSlice).bddAbove
  have hNear := S08.BootstrapContinuation.eventually_all_lt_of_compact
    (F := fun u (s : AddCircle S) => |a u s| - (B + 1)) ht isCompact_univ
    (fun s _ => (ha (t, s) ⟨ht, mem_univ s⟩).abs.sub continuousWithinAt_const)
    (fun s _ => sub_neg.mpr ((hB (mem_range_self s)).trans_lt
      (lt_add_of_pos_right B zero_lt_one)))
  refine ⟨B + 1, ?_⟩
  filter_upwards [hNear, self_mem_nhdsWithin] with u hu hDu
  apply circleField_abs_sub_le hf hDu ((hJ.slices ⟨u, hDu⟩).differentiable one_ne_zero)
  intro s
  have hs := (sub_neg.mp (hu (s : AddCircle S) (mem_univ _))).le
  simpa only [a, circleField_coe df hPer hDu, df] using hs

/-- The two-period quotient uses the exact circle distance in the fourth
jet bootstrap and is continuous through its diagonal. -/
theorem continuousOn_circlePairQuotient {D : Set ℝ} {S : ℝ} [Fact (0 < S)]
    {H a : ℝ → ℝ → ℝ} {ε κ q α : ℝ}
    (hε : 0 < ε) (hα : 0 < α) (hα' : α < 1)
    (hHP : ∀ t ∈ D, Periodic (H t) S) (haP : ∀ t ∈ D, Periodic (a t) S)
    (hH : Continuous (fun z : D × ℝ => H z.1 z.2)) (hPos : ∀ t ∈ D, ∀ s, 0 < H t s)
    (ha : JointSpatialJets 1 (fun t : D => a t)) :
    ContinuousOn (fun p : ℝ × (AddCircle S × AddCircle S) =>
      naturalPairQuotient ε κ q α (circleField H hHP p.1) (circleField a haP p.1) p.2.1 p.2.2)
      (D ×ˢ univ) := by
  have hHeight := continuousOn_circleField hHP hH
  have hJet := continuousOn_circleField haP ha.continuous
  have hHeightPos (u : ℝ) (hu : u ∈ D) (s : AddCircle S) : 0 < circleField H hHP u s := by
    induction s using Quotient.inductionOn with
    | _ s =>
      change 0 < circleField H hHP u (s : AddCircle S)
      rw [circleField_coe H hHP hu]
      exact hPos u hu s
  intro p hp
  obtain ⟨K, hNear⟩ := eventually_circleField_abs_sub_le haP ha hp.1
  let I := {u ∈ D | ∀ x y : AddCircle S,
    |circleField a haP u x - circleField a haP u y| ≤ K * dist x y}
  have hI : I ∈ 𝓝[D] p.1 := by
    filter_upwards [self_mem_nhdsWithin, hNear] with u hu hLip
    exact ⟨hu, hLip⟩
  have hSub : I ⊆ D := fun _ hu => hu.1
  have hCont := continuousOn_naturalPairQuotient (κ := κ) (q := q) hε hα hα'
    (hHeight.mono (prod_mono_left hSub)) (fun u hu => hHeightPos u hu.1)
    (hJet.mono (prod_mono_left hSub)) (fun u hu => hu.2)
  refine (hCont p ⟨mem_of_mem_nhdsWithin hp.1 hI, hp.2⟩).mono_of_mem_nhdsWithin ?_
  rw [nhdsWithin_prod_eq]
  exact Filter.prod_mem_prod hI self_mem_nhdsWithin

end

end DropFormation.Manuscript.AppF.Lemma05BootstrapPeriod
