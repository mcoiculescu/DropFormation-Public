import DropFormation.Manuscript.AppA.Lemma02KornNorm
import DropFormation.Manuscript.AppA.Lemma02WeakIdentity
import DropFormation.Manuscript.AppA.Lemma02WeakRigidGlue
import DropFormation.Manuscript.AppA.Lemma02WeakRigidLocal
import DropFormation.Manuscript.AppA.Lemma03EndExtension
import DropFormation.Manuscript.AppA.Lemma03WeakClosure

/-!
# Weak rigidity in Lemma A.2

The strain identity makes every weak gradient entry locally constant when
the strain vanishes. Connectedness identifies these constants globally.
Subtracting the resulting linear field gives a weakly constant velocity.
-/

open ContinuousLinearMap Filter MeasureTheory Metric Set
open scoped ContDiff Topology

namespace DropFormation.Manuscript.AppA.Lemma02WeakRigid

open Lemma02KornNorm Lemma02WeakIdentity Lemma02WeakRigidGlue Lemma02WeakRigidLocal
  Lemma03EndExtension Lemma03LocalMollify Lemma03WeakClosure

private theorem weakDerivative_gradientEntry_zero {Ω : Set Cartesian}
    {v : Cartesian → Cartesian} {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hv : MemLp v 2 (volume.restrict Ω)) (hA : MemLp A 2 (volume.restrict Ω))
    (hWeak : WeakDerivative volume Ω v A) (hzero : ∀ᵐ x ∂volume.restrict Ω, strain (A x) = 0)
    (i j : Fin 3) :
    WeakDerivative volume Ω (fun x => gradientEntry i j (A x)) 0 := by
  intro e φ hφ hφc hφΩ
  let coord (k : Fin 3) := EuclideanSpace.single k (1 : ℝ)
  have hcoord (l : Fin 3) :
      (∫ x in Ω, testPartial l φ x * gradientEntry i j (A x)) = 0 := by
    rw [show (fun x => testPartial l φ x * gradientEntry i j (A x)) =
      (fun x => testPartial l φ x * A x (coord j) i) by
      funext x
      exact congrArg (fun a => testPartial l φ x * a) (gradientEntry_apply i j (A x))]
    rw [weakDerivative_strain_identity hWeak hv hA hφ hφc hφΩ i j l]
    have hI (a b c : Fin 3) :
        (∫ x in Ω, testPartial c φ x * strain (A x) (coord b) a) = 0 := by
      calc
        _ = ∫ _ in Ω, (0 : ℝ) :=
          integral_congr_ae (hzero.mono fun x hx => by simp [hx])
        _ = 0 := integral_zero Cartesian ℝ
    rw [hI i j l, hI i l j, hI j l i]
    simp
  have hexpand : (∑ k, e k • coord k) = e := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply, coord] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e
  have he (x : Cartesian) : fderiv ℝ φ x e * gradientEntry i j (A x) =
      ∑ l, e l * (testPartial l φ x * gradientEntry i j (A x)) := by
    calc
      _ = fderiv ℝ φ x (∑ l, e l • coord l) * gradientEntry i j (A x) := by rw [hexpand]
      _ = _ := by
        rw [map_sum, Finset.sum_mul]
        simp only [map_smul, smul_eq_mul, mul_assoc, testPartial, coord]
  have hInt (l : Fin 3) : Integrable
      (fun x => e l * (testPartial l φ x * gradientEntry i j (A x))) (volume.restrict Ω) := by
    have hφL : MemLp (testPartial l φ) 2 (volume.restrict Ω) :=
      (contDiff_partial hφ l).continuous.memLp_of_hasCompactSupport
        (hasCompactSupport_partial hφc l)
    exact (hφL.integrable_mul ((gradientEntry i j).comp_memLp' hA)).const_mul _
  change (∫ x in Ω, fderiv ℝ φ x e * gradientEntry i j (A x)) =
    -(∫ x in Ω, φ x * ((0 : Cartesian →L[ℝ] ℝ) e))
  simp only [he, zero_apply, mul_zero, integral_zero, neg_zero]
  rw [integral_finsetSum _ (fun l _ => hInt l)]
  simp only [integral_const_mul, hcoord, mul_zero, Finset.sum_const_zero]

private theorem exists_ae_eq_const_gradient {Ω : Set Cartesian}
    (hΩ : IsOpen Ω) (hConn : IsConnected Ω) {v : Cartesian → Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hv : MemLp v 2 (volume.restrict Ω)) (hA : MemLp A 2 (volume.restrict Ω))
    (hWeak : WeakDerivative volume Ω v A) (hzero : ∀ᵐ x ∂volume.restrict Ω, strain (A x) = 0) :
    ∃ B : Cartesian →L[ℝ] Cartesian, strain B = 0 ∧ A =ᵐ[volume.restrict Ω] fun _ => B := by
  classical
  have hEach (i j : Fin 3) : ∃ c : ℝ,
      (fun x => gradientEntry i j (A x)) =ᵐ[volume.restrict Ω] fun _ => c := by
    apply exists_ae_eq_const_of_locally_ae_eq_const hConn
    intro x hx
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
    have hRhalf : 0 < R / 2 := half_pos hR
    have hsub' : ball x (2 * (R / 2)) ⊆ Ω := by
      rwa [show 2 * (R / 2) = R by ring]
    exact ⟨R / 2, hRhalf, (ball_subset_ball (half_le_self hR.le)).trans hsub,
      exists_ae_eq_const_ball_of_weakDerivative_zero hΩ ((gradientEntry i j).comp_memLp' hA)
        (weakDerivative_gradientEntry_zero hv hA hWeak hzero i j) hRhalf hsub'⟩
  choose c hc using hEach
  have hall : ∀ᵐ x ∂volume.restrict Ω, ∀ i j, gradientEntry i j (A x) = c i j :=
    ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => hc i j))
  have hμ : (volume : Measure Cartesian).restrict Ω ≠ 0 :=
    mt Measure.restrict_eq_zero.mp (hΩ.measure_ne_zero volume hConn.nonempty)
  let : NeBot (ae ((volume : Measure Cartesian).restrict Ω)) := ae_neBot.2 hμ
  obtain ⟨y, hy, hyZero⟩ := (hall.and hzero).exists
  refine ⟨A y, hyZero, ?_⟩
  filter_upwards [hall] with x hx
  ext e i
  have he : (∑ j, e j • EuclideanSpace.single j (1 : ℝ)) = e := by
    simpa only [EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
      (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr e
  have hVec (j : Fin 3) : A x (EuclideanSpace.single j 1) = A y (EuclideanSpace.single j 1) := by
    ext k
    simpa only [gradientEntry_apply] using (hx k j).trans (hy k j).symm
  have hEq : A x e = A y e := by
    conv_lhs => rw [← he, map_sum]
    conv_rhs => rw [← he, map_sum]
    simp only [map_smul, hVec]
  exact congrArg (fun w : Cartesian => w i) hEq

/-- An (H^1) vector field on a connected open domain with zero weak strain
agrees almost everywhere with one rigid velocity. Its weak derivative is
the corresponding constant skew-adjoint linear map. -/
theorem exists_rigid_of_weak_strain_zero {Ω : Set Cartesian} (hΩ : IsOpen Ω)
    (hConn : IsConnected Ω) {v : Cartesian → Cartesian}
    {A : Cartesian → Cartesian →L[ℝ] Cartesian}
    (hv : MemLp v 2 (volume.restrict Ω)) (hA : MemLp A 2 (volume.restrict Ω))
    (hWeak : WeakDerivative volume Ω v A) (hzero : ∀ᵐ x ∂volume.restrict Ω, strain (A x) = 0) :
    ∃ (B : Cartesian →L[ℝ] Cartesian) (b : Cartesian), strain B = 0 ∧
      (v =ᵐ[volume.restrict Ω] fun x => B x + b) ∧ (A =ᵐ[volume.restrict Ω] fun _ => B) := by
  obtain ⟨B, hB, hAB⟩ := exists_ae_eq_const_gradient hΩ hConn hv hA hWeak hzero
  let w : Cartesian → Cartesian := fun x => v x + (-B) x
  obtain ⟨b, hb⟩ :
      ∃ b : Cartesian, w =ᵐ[volume.restrict Ω] fun _ => b := by
    apply exists_ae_eq_const_of_locally_ae_eq_const hConn
    intro x hx
    obtain ⟨R, hR, hsub⟩ := Metric.isOpen_iff.mp hΩ x hx
    let O := ball x R
    let ν := (volume : Measure Cartesian).restrict O
    let : IsFiniteMeasure ν := isFiniteMeasure_restrict.2
      ((measure_mono ball_subset_closedBall).trans_lt
        (isCompact_closedBall x R).measure_lt_top).ne
    have hD : WeakDerivative volume O (fun y => (-B) y) (fun _ => -B) := by
      have hDiff : fderiv ℝ (fun y => (-B) y) = fun _ => -B := by
        funext y
        exact (-B).hasFDerivAt.fderiv
      rw [← hDiff]
      exact weakDerivative_fderiv (-B).contDiff
    have hNB : MemLp (fun y => (-B) y) 2 ν := by
      apply MemLp.of_bound (-B).continuous.aestronglyMeasurable (‖-B‖ * (R + ‖x‖))
      filter_upwards [ae_restrict_mem (μ := volume) (s := O) measurableSet_ball] with y hy
      apply ((-B).le_opNorm y).trans
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      have hy' : dist y x < R := mem_ball.mp hy
      calc
        ‖y‖ = dist y 0 := (dist_zero_right y).symm
        _ ≤ dist y x + dist x 0 := dist_triangle y x 0
        _ ≤ R + ‖x‖ := add_le_add hy'.le (dist_zero_right x).le
    have hvO := hv.mono_measure (Measure.restrict_mono hsub le_rfl)
    have hW : WeakDerivative volume O w 0 := by
      intro e ψ hψ hψc hψO
      let dψ : Cartesian → ℝ := fun y => fderiv ℝ ψ y e
      have hdψ : MemLp dψ 2 ν :=
        ((hψ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
          (hψc.fderiv_apply ℝ e)
      have hIv : Integrable (fun y => dψ y • v y) ν :=
        memLp_one_iff_integrable.mp (hvO.smul hdψ)
      have hIB : Integrable (fun y => dψ y • (-B) y) ν :=
        memLp_one_iff_integrable.mp (hNB.smul hdψ)
      have hWeakO := weakDerivative_restrict hsub hWeak e ψ hψ hψc hψO
      have hABO : A =ᵐ[ν] fun _ => B := ae_mono (Measure.restrict_mono hsub le_rfl) hAB
      rw [integral_congr_ae (hABO.mono fun y hy =>
        congrArg (fun L : Cartesian →L[ℝ] Cartesian => ψ y • L e) hy)] at hWeakO
      change (∫ y, dψ y • (v y + (-B) y) ∂ν) = _
      simp only [smul_add]
      rw [integral_add hIv hIB, hWeakO, hD e ψ hψ hψc hψO]
      simp only [neg_apply, smul_neg, integral_neg, neg_neg, Pi.zero_apply,
        zero_apply, smul_zero, integral_zero, neg_zero]
      change -(∫ y, ψ y • B e ∂ν) + (∫ y, ψ y • B e ∂ν) = 0
      exact neg_add_cancel _
    have hHalf : 0 < R / 2 := half_pos hR
    have hBall : ball x (2 * (R / 2)) ⊆ O := by
      rw [show 2 * (R / 2) = R by ring]
    exact ⟨R / 2, hHalf, (ball_subset_ball (half_le_self hR.le)).trans hsub,
      exists_ae_eq_const_ball_of_weakDerivative_zero isOpen_ball (hvO.add hNB) hW hHalf hBall⟩
  refine ⟨B, b, hB, hb.mono (fun x hx => ?_), hAB⟩
  change v x + (-B) x = b at hx
  rw [neg_apply, ← sub_eq_add_neg] at hx
  exact (sub_eq_iff_eq_add.mp hx).trans (add_comm b (B x))

end DropFormation.Manuscript.AppA.Lemma02WeakRigid
