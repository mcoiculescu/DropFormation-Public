import DropFormation.Manuscript.AppF.Prop01ModelUniformJets
import DropFormation.Definitions.PeriodicSobolevContinuity

/-!
# Sobolev openness of the strict initial jet estimates

At the Sobolev threshold of Proposition F.1, the classical axial jets
depend continuously on the datum in the uniform topology. Compactness
of the axial circle makes each strict pointwise jet inequality open.
-/

noncomputable section

namespace DropFormation.Manuscript.AppF.Prop01Model

open Set
open scoped Topology

private def sobolevCircleJet {L s : ℝ} [Fact (0 < L)] (j : ℕ) (hs : (j : ℝ) + 1 / 2 < s)
    (f : PeriodicSobolev L s) : C(AddCircle L, ℝ) :=
  ⟨(circleJet_periodic L j f.continuousProfile).lift,
    continuous_quot_lift _ ((f.contDiff_continuousProfile_lift j hs).continuous_iteratedDeriv j le_rfl)⟩

private theorem continuous_sobolevCircleJet {L s : ℝ} [Fact (0 < L)] (j : ℕ)
    (hs : (j : ℝ) + 1 / 2 < s) :
    Continuous (sobolevCircleJet (L := L) j hs) := by
  let K : NNReal := ⟨PeriodicSobolev.uniformJetConstant L s j hs, norm_nonneg _⟩
  have hK : LipschitzWith K (sobolevCircleJet (L := L) j hs) := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    apply (ContinuousMap.dist_le (mul_nonneg K.2 dist_nonneg)).mpr
    intro z
    induction z using Quotient.inductionOn with
    | _ x =>
      change dist (circleJet L j f.continuousProfile x) (circleJet L j g.continuousProfile x) ≤ _
      rw [Real.dist_eq]
      exact PeriodicSobolev.abs_jet_profile_sub_le f g j j le_rfl hs x
  exact hK.continuous

private theorem continuous_sobolevCircleJet_eval {L s : ℝ} [Fact (0 < L)] (j : ℕ)
    (hs : (j : ℝ) + 1 / 2 < s) :
    Continuous (fun p : PeriodicSobolev L s × AddCircle L => sobolevCircleJet j hs p.1 p.2) :=
  continuous_eval.comp ((continuous_sobolevCircleJet (L := L) j hs).comp continuous_fst
    |>.prodMk continuous_snd)

private theorem sobolevCircleJet_zero {L s : ℝ} [Fact (0 < L)]
    (hs : ((0 : ℕ) : ℝ) + 1 / 2 < s) (f : PeriodicSobolev L s) (z : AddCircle L) :
    sobolevCircleJet 0 hs f z = f.continuousProfile z := by
  induction z using Quotient.inductionOn with
  | _ x =>
    change circleJet L 0 f.continuousProfile x = f.continuousProfile (x : AddCircle L)
    simp only [circleJet, iteratedDeriv_zero, liftCircle]

private theorem isOpen_forall_fiber {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {U : Set (X × Y)} (hU : IsOpen U) :
    IsOpen {x : X | ∀ y : Y, (x, y) ∈ U} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hProd : ({x} : Set X) ×ˢ (univ : Set Y) ⊆ U := by
    rintro ⟨y, z⟩ hz
    have hy : y = x := mem_singleton_iff.mp hz.1
    subst y
    exact hx z
  obtain ⟨V, W, hV, hW, hXV, hYW, hVW⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hU hProd
  apply Filter.mem_of_superset (hV.mem_nhds (hXV (mem_singleton x)))
  intro y hy z
  exact hVW ⟨hy, hYW (mem_univ z)⟩

private theorem continuous_sobolev_height {L s : ℝ} [Fact (0 < L)]
    (hs : ((0 : ℕ) : ℝ) + 1 / 2 < s) :
    Continuous (fun p : PeriodicSobolev L s × AddCircle L => p.1.continuousProfile p.2) := by
  simpa only [sobolevCircleJet_zero] using continuous_sobolevCircleJet_eval (L := L) 0 hs

private theorem isOpen_positive_sobolev_height {L s : ℝ} [Fact (0 < L)]
    (hs : ((0 : ℕ) : ℝ) + 1 / 2 < s) :
    IsOpen {f : PeriodicSobolev L s | ∀ z : ℝ, 0 < liftCircle L f.continuousProfile z} := by
  have hOpen : IsOpen
      {p : PeriodicSobolev L s × AddCircle L | 0 < p.1.continuousProfile p.2} :=
    isOpen_lt continuous_const (continuous_sobolev_height (L := L) hs)
  convert isOpen_forall_fiber hOpen using 1
  ext f
  constructor
  · intro hf z
    induction z using Quotient.inductionOn with
    | _ x => exact hf x
  · intro hf x
    exact hf (x : AddCircle L)

private theorem isOpen_single_scaled_jet {L s : ℝ} [Fact (0 < L)]
    (j : ℕ) (hs : (j : ℝ) + 1 / 2 < s) (B ε ω η : ℝ) (hω : 0 ≤ ω) (hη : 0 ≤ η) :
    IsOpen {f : PeriodicSobolev L s | ∀ z : ℝ,
      |scaledEulerianJet (liftCircle L f.continuousProfile) j z| <
        B * ((ε * (min 1 (liftCircle L f.continuousProfile z)) ^ ω) ^ η)} := by
  have hs₀ : ((0 : ℕ) : ℝ) + 1 / 2 < s := by linarith [Nat.cast_nonneg (α := ℝ) j]
  let height := fun p : PeriodicSobolev L s × AddCircle L => p.1.continuousProfile p.2
  let deriv := fun p : PeriodicSobolev L s × AddCircle L => sobolevCircleJet j hs p.1 p.2
  have hHeight : Continuous height := continuous_sobolev_height hs₀
  have hDeriv : Continuous deriv := continuous_sobolevCircleJet_eval j hs
  have hLeft : Continuous (fun p => |height p ^ (j - 1) * deriv p|) :=
    ((hHeight.pow _).mul hDeriv).abs
  have hWeight : Continuous (fun p => ε * (min 1 (height p)) ^ ω) :=
    continuous_const.mul ((Real.continuous_rpow_const hω).comp (continuous_const.min hHeight))
  have hRight : Continuous (fun p => B * ((ε * (min 1 (height p)) ^ ω) ^ η)) :=
    continuous_const.mul ((Real.continuous_rpow_const hη).comp hWeight)
  convert isOpen_forall_fiber (isOpen_lt hLeft hRight) using 1
  ext f
  constructor
  · intro hf z
    induction z using Quotient.inductionOn with
    | _ x => exact hf x
  · intro hf x
    exact hf (x : AddCircle L)

/-- Positivity and all the strict initial jet inequalities are open in the Sobolev metric. -/
theorem isOpen_strict_initial_jet_profiles {L s : ℝ} [Fact (0 < L)]
    (hs : 23 / 2 < s) (B ε ω κ : ℝ) (hω : 0 ≤ ω) (hκ : 0 ≤ κ) :
    IsOpen {f : PeriodicSobolev L s |
      (∀ z : ℝ, 0 < liftCircle L f.continuousProfile z) ∧
      ∀ (j : ℕ), 0 < j → j ≤ 11 → ∀ z : ℝ,
        |scaledEulerianJet (liftCircle L f.continuousProfile) j z| <
          B * ((ε * (min 1 (liftCircle L f.continuousProfile z)) ^ ω) ^ initialJetExponent κ j)} := by
  have hs₀ : ((0 : ℕ) : ℝ) + 1 / 2 < s := by linarith
  let P := {f : PeriodicSobolev L s | ∀ z : ℝ, 0 < liftCircle L f.continuousProfile z}
  let Q := fun j : Fin 11 => {f : PeriodicSobolev L s | ∀ z : ℝ,
    |scaledEulerianJet (liftCircle L f.continuousProfile) (j + 1) z| <
      B * ((ε * (min 1 (liftCircle L f.continuousProfile z)) ^ ω) ^
        initialJetExponent κ (j + 1))}
  have hP : IsOpen P := isOpen_positive_sobolev_height hs₀
  have hQ : ∀ j, IsOpen (Q j) := by
    intro j
    have hj : (j : ℕ) + 1 ≤ 11 := j.isLt
    have hj' : (((j : ℕ) + 1 : ℕ) : ℝ) ≤ 11 := by exact_mod_cast hj
    have hsj : (((j : ℕ) + 1 : ℕ) : ℝ) + 1 / 2 < s := by linarith
    have hExp : 0 ≤ initialJetExponent κ ((j : ℕ) + 1) := by
      unfold initialJetExponent
      split
      · positivity
      · exact hκ
    exact isOpen_single_scaled_jet _ hsj B ε ω _ hω hExp
  convert hP.inter (isOpen_iInter_of_finite hQ) using 1
  ext f
  change (_ ∧ _) ↔ f ∈ P ∩ _
  rw [mem_inter_iff, mem_iInter]
  apply and_congr_right
  intro _
  constructor
  · intro hf j z
    exact hf ((j : ℕ) + 1) (by omega) j.isLt z
  · intro hf j h₁ h₁₁ z
    have hj : j - 1 < 11 := by omega
    have hSucc : j - 1 + 1 = j := by omega
    simpa only [hSucc] using (hf ⟨j - 1, hj⟩) z

/-- Positive Sobolev profiles satisfying the strict initial axial-jet inequalities. -/
def strictInitialJetProfiles (L s : ℝ) [Fact (0 < L)] (B ε ω κ : ℝ) : Set (PeriodicSobolev L s) :=
  {f | (∀ z : ℝ, 0 < liftCircle L f.continuousProfile z) ∧
    ∀ (j : ℕ), 0 < j → j ≤ 11 → ∀ z : ℝ,
      |scaledEulerianJet (liftCircle L f.continuousProfile) j z| <
        B * ((ε * (min 1 (liftCircle L f.continuousProfile z)) ^ ω) ^ initialJetExponent κ j)}

/-- The model witnesses nonemptiness of the open set defined by positivity and the strict
jet conditions, with one constant uniform in the two small parameters. -/
theorem exists_nonempty_open_strict_initial_jet_profiles (δ : ℝ) (hδ : 2 < δ) (hδ₃ : δ < 3)
    {L₁ κ s : ℝ} (hL₁ : 0 < L₁) (hκ₀ : 0 ≤ κ) (hκ₆ : κ ≤ 6) (hs : 23 / 2 < s) :
    ∃ B : ℝ, 0 < B ∧ ∀ (m ε : ℝ) (_hm : 0 < m) (_hm₁ : m ≤ 1) (hε : 0 < ε) (_hε₁ : ε ≤ 1),
      let _ : Fact (0 < L₁ / ε) := ⟨div_pos hL₁ hε⟩
      IsOpen (strictInitialJetProfiles (L₁ / ε) s B ε (3 - δ) κ) ∧
        (strictInitialJetProfiles (L₁ / ε) s B ε (3 - δ) κ).Nonempty := by
  obtain ⟨B, hB, hJet⟩ := modelGraph_strict_initial_jets δ hδ hδ₃ hL₁ hκ₆
  refine ⟨B, hB, ?_⟩
  intro m ε hm hm₁ hε hε₁
  let hL := div_pos hL₁ hε
  let : Fact (0 < L₁ / ε) := ⟨hL⟩
  refine ⟨isOpen_strict_initial_jet_profiles hs B ε (3 - δ) κ (sub_nonneg.mpr hδ₃.le) hκ₀, ?_⟩
  let f := modelSobolev (L := L₁ / ε) hm δ hδ s
  refine ⟨f, ?_⟩
  have hProfile : f.continuousProfile = modelGraph hL hm δ hδ :=
    continuousProfile_modelSobolev hm δ hδ (by linarith)
  rw [strictInitialJetProfiles, Set.mem_ofPred_eq, hProfile]
  exact ⟨fun z => modelGraph_pos hL hm δ hδ (z : AddCircle (L₁ / ε)),
      fun j hj hjk z => hJet m ε hm hm₁ hε hε₁ j hj hjk z⟩

end DropFormation.Manuscript.AppF.Prop01Model
