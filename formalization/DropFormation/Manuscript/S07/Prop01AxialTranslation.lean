import DropFormation.Definitions.LittleHolderEstimates
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Axial translations of little Hölder profiles

The parameter argument for Proposition 7.1 uses the orbit
\(s \mapsto x(\cdot+s)\) in the little Hölder space.
-/

namespace DropFormation.Manuscript.S07.Prop01AxialTranslation

open scoped ContDiff ENNReal

noncomputable section

variable {L α : ℝ} {k : ℕ}

/-- Translation by a real displacement on the periodic quotient. -/
def axialTranslate {E : Type*} (s : ℝ) (f : AddCircle L → E) : AddCircle L → E :=
  fun z => f (z + (s : AddCircle L))

@[simp] theorem axialTranslate_apply {E : Type*}
    (s : ℝ) (f : AddCircle L → E) (z : AddCircle L) :
    axialTranslate s f z = f (z + (s : AddCircle L)) := rfl

@[simp] theorem axialTranslate_zero_shift {E : Type*} (f : AddCircle L → E) :
    axialTranslate 0 f = f := by
  funext z
  simp

theorem axialTranslate_add {E : Type*} (s t : ℝ) (f : AddCircle L → E) :
    axialTranslate s (axialTranslate t f) = axialTranslate (s + t) f := by
  funext z
  simp only [axialTranslate_apply, AddCircle.coe_add, add_assoc]

@[simp] theorem axialTranslate_zero (s : ℝ) :
    axialTranslate s (0 : AddCircle L → ℝ) = 0 := rfl

@[simp] theorem liftCircle_axialTranslate {E : Type*}
    (s : ℝ) (f : AddCircle L → E) (z : ℝ) :
    liftCircle L (axialTranslate s f) z = liftCircle L f (z + s) := by
  simp only [liftCircle, axialTranslate_apply, AddCircle.coe_add]

@[simp] theorem circleJet_axialTranslate
    (s : ℝ) (f : AddCircle L → ℝ) (j : ℕ) (z : ℝ) :
    circleJet L j (axialTranslate s f) z = circleJet L j f (z + s) := by
  unfold circleJet
  rw [show liftCircle L (axialTranslate s f) = (fun x => liftCircle L f (x + s)) from
    funext (liftCircle_axialTranslate s f)]
  exact congrFun (iteratedDeriv_comp_add_const j (liftCircle L f) s) z

theorem contDiff_axialTranslate {n : ℕ∞ω}
    (s : ℝ) {f : AddCircle L → ℝ} (hf : ContDiff ℝ n (liftCircle L f)) :
    ContDiff ℝ n (liftCircle L (axialTranslate s f)) := by
  rw [show liftCircle L (axialTranslate s f) = (fun x => liftCircle L f (x + s)) from
    funext (liftCircle_axialTranslate s f)]
  exact hf.comp (contDiff_id.add contDiff_const)

theorem holderEDist_axialTranslate (s : ℝ) (f g : AddCircle L → ℝ) :
    holderEDist L k α (axialTranslate s f) (axialTranslate s g) = holderEDist L k α f g := by
  have hsurj : Function.Surjective (fun z : ℝ => z + s) := by
    intro z
    exact ⟨z - s, sub_add_cancel z s⟩
  unfold holderEDist holderJetEDist
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [circleJet_axialTranslate]
    exact hsurj.iSup_comp (fun z : ℝ => edist (circleJet L j f z) (circleJet L j g z))
  · let term (x y : ℝ) : ℝ≥0∞ :=
      if (x : AddCircle L) = (y : AddCircle L) then 0 else
        edist (circleJet L k f x - circleJet L k f y)
          (circleJet L k g x - circleJet L k g y) /
          ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α)
    calc
      _ = ⨆ (x : ℝ) (y : ℝ), term (x + s) (y + s) := by
        unfold holderIncrementEDist
        refine iSup_congr fun x => iSup_congr fun y => ?_
        have hxy : ((x + s : ℝ) : AddCircle L) = ((y + s : ℝ) : AddCircle L) ↔
            (x : AddCircle L) = (y : AddCircle L) := by
          rw [AddCircle.coe_add, AddCircle.coe_add, add_left_inj]
        have hd : dist ((x + s : ℝ) : AddCircle L) ((y + s : ℝ) : AddCircle L) =
            dist (x : AddCircle L) (y : AddCircle L) := by
          rw [AddCircle.coe_add, AddCircle.coe_add, dist_add_right]
        simp only [term, hxy, hd]
        split_ifs
        · rfl
        change edist
            (circleJet L k (axialTranslate s f) x - circleJet L k (axialTranslate s f) y)
            (circleJet L k (axialTranslate s g) x - circleJet L k (axialTranslate s g) y) /
            ENNReal.ofReal (dist (x : AddCircle L) (y : AddCircle L) ^ α) = _
        simp only [circleJet_axialTranslate]
      _ = ⨆ (x : ℝ) (y : ℝ), term x y := by
        calc
          _ = ⨆ (x : ℝ) (y : ℝ), term (x + s) y :=
            iSup_congr fun x => hsurj.iSup_comp (term (x + s))
          _ = _ := hsurj.iSup_comp (fun x : ℝ => ⨆ y : ℝ, term x y)
      _ = _ := rfl

/-- Axial translation acts on the classical Hölder space. -/
def translateHolderProfile (s : ℝ) (f : HolderProfile L k α) : HolderProfile L k α :=
  ⟨axialTranslate s f.val, contDiff_axialTranslate s f.property.1, by
    have h := holderEDist_axialTranslate (k := k) (α := α) s f.val 0
    rw [axialTranslate_zero] at h
    exact h.symm ▸ f.property.2⟩

@[simp] theorem translateHolderProfile_dist (s : ℝ) (f g : HolderProfile L k α) :
    dist (translateHolderProfile s f) (translateHolderProfile s g) = dist f g := by
  rw [holderProfile_dist, holderProfile_dist]
  change (holderEDist L k α (axialTranslate s f.val) (axialTranslate s g.val)).toReal =
    (holderEDist L k α f.val g.val).toReal
  rw [holderEDist_axialTranslate]

theorem translateHolderProfile_mem_smooth (s : ℝ) {f : HolderProfile L k α}
    (hf : f ∈ smoothHolderProfiles L k α) :
    translateHolderProfile s f ∈ smoothHolderProfiles L k α := by
  change ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L f.val) at hf
  change ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (axialTranslate s f.val))
  exact contDiff_axialTranslate s hf

theorem translateHolderProfile_mem_closure (s : ℝ) {f : HolderProfile L k α}
    (hf : f ∈ closure (smoothHolderProfiles L k α)) :
    translateHolderProfile s f ∈ closure (smoothHolderProfiles L k α) := by
  rw [Metric.mem_closure_iff] at hf ⊢
  intro ε hε
  obtain ⟨g, hg, hdist⟩ := hf ε hε
  exact ⟨translateHolderProfile s g, translateHolderProfile_mem_smooth s hg,
    by rwa [translateHolderProfile_dist]⟩

private def translateLittleHolderFun (s : ℝ) (f : LittleHolder L k α) : LittleHolder L k α :=
  ⟨translateHolderProfile s f.val, translateHolderProfile_mem_closure s f.property⟩

/-- Axial translation is a linear isometric equivalence of the little Hölder space. -/
def translateLittleHolder (s : ℝ) : LittleHolder L k α ≃ₗᵢ[ℝ] LittleHolder L k α where
  toFun := translateLittleHolderFun s
  invFun := translateLittleHolderFun (-s)
  left_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    change axialTranslate (-s) (axialTranslate s f.val.val) = f.val.val
    simp only [axialTranslate_add, neg_add_cancel, axialTranslate_zero_shift]
  right_inv f := by
    apply Subtype.ext
    apply Subtype.ext
    change axialTranslate s (axialTranslate (-s) f.val.val) = f.val.val
    simp only [axialTranslate_add, add_neg_cancel, axialTranslate_zero_shift]
  map_add' f g := rfl
  map_smul' c f := rfl
  norm_map' f := by
    rw [littleHolder_norm, littleHolder_norm]
    change (holderEDist L k α (axialTranslate s f.val.val) 0).toReal = _
    simpa only [axialTranslate_zero] using congrArg ENNReal.toReal
      (holderEDist_axialTranslate (k := k) (α := α) s f.val.val 0)

@[simp] theorem translateLittleHolder_apply (s : ℝ) (f : LittleHolder L k α)
    (z : AddCircle L) :
    translateLittleHolder s f z = f (z + (s : AddCircle L)) := rfl

end

end DropFormation.Manuscript.S07.Prop01AxialTranslation
