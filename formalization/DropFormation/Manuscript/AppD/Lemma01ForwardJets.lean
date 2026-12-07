import DropFormation.Manuscript.AppD.Lemma01CylinderJets

/-!
# Forward frequency tests in Lemma D.1

The initial-time multiplier is the backward test with the sign of the
generator reversed. Its time integral differentiates with the negative
cylinder generator.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace DropFormation.Manuscript.AppD.Lemma01WeakJets

open DropFormation.Manuscript.AppD.Lemma01PropagatorPhase
open DropFormation.Manuscript.AppD.Lemma01PropagatorAnalytic

noncomputable section

def forwardJets {K : ℝ} (A : ℝ → JetSpace K) (a : ℝ) (φ : JetSpace K) (u : ℝ) : JetSpace K :=
  backwardJets (fun v => -A v) a φ u

@[simp] theorem forwardJets_initial {K : ℝ} (A : ℝ → JetSpace K) (a : ℝ) (φ : JetSpace K) :
    forwardJets A a φ a = φ :=
  backwardJets_terminal (fun v => -A v) a φ

theorem continuousOn_forwardJets {K a b : ℝ} {A : ℝ → JetSpace K} (φ : JetSpace K)
    (hA : IntervalIntegrable A volume a b) :
    ContinuousOn (forwardJets A a φ) (uIcc a b) := by
  rw [uIcc_comm]
  exact continuousOn_backwardJets φ hA.symm.neg

private theorem neg_mul_forwardJets {K a : ℝ} {A : ℝ → JetSpace K} (φ : JetSpace K) (v : ℝ) :
    mulJets (-A v) (forwardJets A a φ v) = -mulJets (A v) (forwardJets A a φ v) := by
  change (multiplierOnJets K (-A v)) (forwardJets A a φ v) =
    -(multiplierOnJets K (A v)) (forwardJets A a φ v)
  simp

theorem intervalIntegrable_mul_forwardJets {K a b : ℝ} {A : ℝ → JetSpace K} (φ : JetSpace K)
    (hA : IntervalIntegrable A volume a b) :
    IntervalIntegrable (fun v => mulJets (A v) (forwardJets A a φ v)) volume a b := by
  have h := (intervalIntegrable_mul_backwardJets φ hA.symm.neg).neg.symm
  change IntervalIntegrable (fun v => -mulJets (-A v) (forwardJets A a φ v)) volume a b at h
  simpa only [neg_mul_forwardJets, neg_neg] using h

theorem forwardJets_integral_eq {K a b : ℝ} {A : ℝ → JetSpace K} (φ : JetSpace K)
    (hA : IntervalIntegrable A volume a b) : ∀ u ∈ uIcc a b,
    forwardJets A a φ u = φ - ∫ v in a..u, mulJets (A v) (forwardJets A a φ v) := by
  let G := fun v => -mulJets (A v) (forwardJets A a φ v)
  have hG : IntervalIntegrable G volume a b := (intervalIntegrable_mul_forwardJets φ hA).neg
  have hback (u : ℝ) (hu : u ∈ uIcc a b) :
      forwardJets A a φ u = forwardJets A a φ b + ∫ v in b..u, G v := by
    have h := backwardJets_integral_eq φ hA.symm.neg u (uIcc_comm a b ▸ hu)
    change forwardJets A a φ u = forwardJets A a φ b +
      ∫ v in b..u, mulJets (-A v) (forwardJets A a φ v) at h
    simpa only [neg_mul_forwardJets, G] using h
  intro u hu
  have hGau : IntervalIntegrable G volume a u := hG.mono_set (uIcc_subset_uIcc left_mem_uIcc hu)
  calc
    _ = forwardJets A a φ b + ∫ v in b..u, G v := hback u hu
    _ = (forwardJets A a φ b + ∫ v in b..a, G v) + ∫ v in a..u, G v := by
      rw [add_assoc, intervalIntegral.integral_add_adjacent_intervals hG.symm hGau]
    _ = _ := by
      rw [← hback a left_mem_uIcc, forwardJets_initial]
      simp only [G, intervalIntegral.integral_neg, sub_eq_add_neg]

theorem forwardJets_eq_cylinderMultiplier {a r θ : ℝ → ℝ} {s u R : ℝ} (hsu : s ≤ u)
    (h : PhaseCoefficients (volume.restrict (Ioc s u)) a r θ R) (K : ℝ)
    (φ : ℝ → ℂ) (hφ : ContDiff ℝ 2 φ) :
    forwardJets (cylinderGeneratorJets K a r θ) s (jetEmbedding K φ hφ) u =
      jetEmbedding K (evolutionMultiplier (volume.restrict (Ioc s u)) a r θ * φ)
        ((contDiff_evolutionMultiplier h 2).mul hφ) := by
  have heq : forwardJets (cylinderGeneratorJets K a r θ) s (jetEmbedding K φ hφ) u =
      backwardJets (cylinderGeneratorJets K a r θ) u (jetEmbedding K φ hφ) s := by
    unfold forwardJets backwardJets
    rw [intervalIntegral.integral_neg]
    rw [intervalIntegral.integral_symm u s, neg_neg]
  rw [heq]
  exact backwardJets_eq_cylinderMultiplier hsu h K φ hφ

end

end DropFormation.Manuscript.AppD.Lemma01WeakJets
