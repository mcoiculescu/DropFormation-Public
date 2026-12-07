import DropFormation.Definitions.LittleHolderComplete
import DropFormation.Manuscript.AppF.Lemma05InverseLabelContinuity
import DropFormation.Manuscript.AppF.Prop01ParametricJets
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Spatial orders of the volume-label fields in Lemma F.5

The spatial inverse derivative gains one order over the Eulerian radius.
The two temporal equations from Proposition 2.1 then give the asserted
spatial orders of the inverse-label and radius time derivatives.
-/

namespace DropFormation.Manuscript.AppF.Lemma05LabelJets

open Set
open scoped ContDiff NNReal
open DropFormation.Manuscript.S02.Prop01
open DropFormation.Manuscript.AppF.Lemma05InverseLabelContinuity

/-- Little Hölder continuity controls each lifted spatial derivative in
the supremum norm. Evaluation then gives its joint continuity. -/
theorem jointSpatialJets_littleHolder {T : Type*} [TopologicalSpace T]
    {L α : ℝ} [Fact (0 < L)] {n : ℕ} {U : T → LittleHolder L n α} (hU : Continuous U) :
    JointSpatialJets n (fun t => liftCircle L (U t)) := by
  refine ⟨fun t => (U t).val.property.1, ?_⟩
  intro j hj
  let e (f : HolderProfile L n α) : C(AddCircle L, ℝ) :=
    ⟨(circleJet_periodic L j f.val).lift, continuous_quot_lift _
      (f.property.1.continuous_iteratedDeriv j (by exact_mod_cast hj))⟩
  have hLipschitz : LipschitzWith 1 e := by
    apply LipschitzWith.of_dist_le_mul
    intro f g
    simp only [NNReal.coe_one, one_mul]
    apply (ContinuousMap.dist_le dist_nonneg).mpr
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact dist_circleJet_le_dist_holderProfile hj f g x
  have hLift : Continuous (fun t => e (U t).val) :=
    hLipschitz.continuous.comp (continuous_subtype_val.comp hU)
  exact continuous_eval.comp ((hLift.comp continuous_fst).prodMk
    ((AddCircle.continuous_mk' L).comp continuous_snd))

private theorem inverseSpatialJets_succ {T : Type*} [TopologicalSpace T] {n : ℕ}
    {G Z : T → ℝ → ℝ} (hG : JointSpatialJets n G) (hZ : JointSpatialJets n Z)
    (hPos : ∀ t s, 0 < G t s)
    (hD : ∀ t s, HasDerivAt (Z t) ((G t (Z t s) ^ 2)⁻¹) s) :
    JointSpatialJets (n + 1) Z := by
  apply JointSpatialJets.of_deriv hZ.continuous (fun t s => (hD t s).differentiableAt)
  have hEq : (fun t => deriv (Z t)) = fun t s => ((G t (Z t s) ^ 2)⁻¹) := by
    funext t s
    exact (hD t s).deriv
  rw [hEq]
  have h := hG.comp hZ
  simpa only [pow_two] using (h.mul h).inv
    (fun t s => mul_ne_zero (hPos t (Z t s)).ne' (hPos t (Z t s)).ne')

private theorem inverseSpatialJets {T : Type*} [TopologicalSpace T] {n : ℕ}
    {G Z : T → ℝ → ℝ} (hG : JointSpatialJets n G)
    (hZ : Continuous (fun p : T × ℝ => Z p.1 p.2))
    (hPos : ∀ t s, 0 < G t s)
    (hD : ∀ t s, HasDerivAt (Z t) ((G t (Z t s) ^ 2)⁻¹) s) :
    JointSpatialJets (n + 1) Z := by
  induction n with
  | zero => exact inverseSpatialJets_succ hG (.zero hZ) hPos hD
  | succ n ih => exact inverseSpatialJets_succ hG (ih (hG.of_le (Nat.le_succ n))) hPos hD

/-- The label fields and their time derivatives have the exact derivative
orders of F.5 once the fixed-cylinder Stokes fields give the mean velocity
and the tension. The time variable is the evolution interval subtype. -/
theorem labelEvolution_jets {L η γ : ℝ} {times : Set ℝ} {t₀ : ℝ}
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    {A Z : ℝ → ℝ → ℝ} (hRed : VolumeLabelReduction η γ times t₀ h u p A Z)
    (hγ : 0 < γ) (hPos : ∀ t ∈ times, ∀ z, 0 < h t z)
    (hG : JointSpatialJets 10 (fun (t : times) => liftCircle L (h t)))
    (hV : JointSpatialJets 9 (fun (t : times) z =>
      meanVelocity (fun x τ => liftCircle L (h τ) x) (flux h u) z t))
    (hT : Continuous (fun t : times => tension η γ h u p t)) :
    let H (t : times) (s : ℝ) := liftCircle L (h t) (Z s t)
    let V (t : times) (s : ℝ) :=
      meanVelocity (fun x τ => liftCircle L (h τ) x) (flux h u) (Z s t) t
    let E (t : times) (s : ℝ) := sectionError η γ h u p (Z s t) t
    let Ht (t : times) (s : ℝ) := γ / (6 * η) *
      (1 - (tension η γ h u p t - E t s) / (γ * H t s))
    JointSpatialJets 11 (fun (t : times) s => Z s t) ∧ JointSpatialJets 10 H ∧
      JointSpatialJets 9 V ∧ JointSpatialJets 8 E ∧ JointSpatialJets 8 Ht ∧
      ∀ t : times, ∀ s, HasDerivWithinAt (Z s) (V t s) times t ∧
        HasDerivWithinAt (fun τ => liftCircle L (h τ) (Z s τ)) (Ht t s) times t := by
  let G (t : times) := liftCircle L (h t)
  let V (t : times) (z : ℝ) := meanVelocity (fun x τ => liftCircle L (h τ) x) (flux h u) z t
  let T (t : times) := tension η γ h u p t
  let z (t : times) (s : ℝ) := Z s t
  let E (t : times) (s : ℝ) := sectionError η γ h u p s t
  have hPositive (t : times) (s : ℝ) : 0 < G t s := hPos t t.2 _
  have hInv : JointSpatialJets 11 z := inverseSpatialJets hG (continuous_volumeLabel_inverse hRed hPos) hPositive
    (fun t s => hRed.inverseAxial s t t.2)
  have hH : JointSpatialJets 10 (fun t s => G t (z t s)) := hG.comp (hInv.of_le (by omega))
  have hLabelV : JointSpatialJets 9 (fun t s => V t (z t s)) := hV.comp (hInv.of_le (by omega))
  have hEeq : E = fun t s => T t - γ * G t s - 3 * η * G t s ^ 2 * deriv (V t) s := by
    funext t s
    have hConst := is_const_of_deriv_eq_zero
      (fun x => (hRed.forceBalance x t t.2).differentiableAt)
      (fun x => (hRed.forceBalance x t t.2).deriv) s 0
    exact congrArg (fun F : ℝ => F / Real.pi - γ * G t s - 3 * η * G t s ^ 2 * deriv (V t) s) hConst
  have hE : JointSpatialJets 8 E := by
    have h := hG.of_le (k := 8) (by omega)
    have hγG := (JointSpatialJets.constant_in_space (continuous_const (y := γ))).mul h
    have hDiff := ((JointSpatialJets.constant_in_space (continuous_const (y := (3 : ℝ) * η))).mul
      (h.mul h)).mul hV.deriv
    rw [hEeq]
    simpa only [sub_eq_add_neg, pow_two, mul_assoc] using
      ((JointSpatialJets.constant_in_space hT).add hγG.neg).add hDiff.neg
  have hLabelE : JointSpatialJets 8 (fun t s => E t (z t s)) := hE.comp (hInv.of_le (by omega))
  have hDenom := (JointSpatialJets.constant_in_space (continuous_const (y := γ))).mul
    (hH.of_le (k := 8) (by omega))
  have hRecip := hDenom.inv (fun t s => mul_ne_zero hγ.ne' (hPositive t (z t s)).ne')
  have hNumer := (JointSpatialJets.constant_in_space hT).add hLabelE.neg
  have hOne := (JointSpatialJets.constant_in_space (continuous_const (y := (1 : ℝ)))).add
    (hNumer.mul hRecip).neg
  have hTime :=
    (JointSpatialJets.constant_in_space (continuous_const (y := γ / (6 * η)))).mul hOne
  refine ⟨hInv, hH, hLabelV, hLabelE, ?_, fun t s => ⟨hRed.inverseTime s t t.2, hRed.radiusLaw s t t.2⟩⟩
  simpa only [sub_eq_add_neg, div_eq_mul_inv] using hTime

/-- In the normalization `η = γ = 1`, subtracting the explicit second-order
comparison in (red:closure2) preserves the eight label derivatives. -/
theorem labelRemainder_jets {T : Type*} [TopologicalSpace T]
    {G Z E : T → ℝ → ℝ} {tension : T → ℝ}
    (hG : JointSpatialJets 10 G) (hZ : JointSpatialJets 8 Z) (hE : JointSpatialJets 8 E)
    (hT : Continuous tension) :
    JointSpatialJets 8 (fun t s => E t s -
      (((3 * G t (Z t s) + tension t) * G t (Z t s) * deriv (deriv (G t)) (Z t s) +
        (G t (Z t s) - 3 * tension t) * deriv (G t) (Z t s) ^ 2) / 4)) := by
  have h := (hG.of_le (k := 8) (by omega)).comp hZ
  have hFirst := (hG.deriv.of_le (k := 8) (by omega)).comp hZ
  have hSecond := hG.deriv.deriv.comp hZ
  have hTj : JointSpatialJets 8 (fun t _ => tension t) := .constant_in_space hT
  have hThree : JointSpatialJets 8 (fun (_ : T) _ => (3 : ℝ)) := .constant_in_space continuous_const
  have hPart₁ := (((hThree.mul h).add hTj).mul h).mul hSecond
  have hPart₂ := (h.add (hThree.mul hTj).neg).mul (hFirst.mul hFirst)
  have hScale : JointSpatialJets 8 (fun (_ : T) _ => (4 : ℝ)⁻¹) := .constant_in_space continuous_const
  simpa only [sub_eq_add_neg, pow_two, div_eq_mul_inv] using hE.add (((hPart₁.add hPart₂).mul hScale).neg)

end DropFormation.Manuscript.AppF.Lemma05LabelJets
