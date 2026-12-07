import DropFormation.Manuscript.AppG.ExteriorShiftPullback

/-!
# Jointly smooth periodic graphs as little Hölder curves

The time jets of a jointly smooth graph are smooth periodic profiles. Compact
uniform control of the spatial jets gives continuity in the little Hölder norm.
The Banach-valued fundamental theorem of calculus then identifies the strong
time derivatives.
-/

namespace DropFormation.Manuscript.AppG.JointSmoothHolder

open ExteriorShift Set
open scoped ContDiff

private noncomputable def directionalJet (d : ℝ × ℝ) (H : ℝ × ℝ → ℝ) : ℕ → ℝ × ℝ → ℝ
  | 0 => H
  | m + 1 => fun p => fderiv ℝ (directionalJet d H m) p d

private theorem contDiff_directionalJet {H : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H) (d : ℝ × ℝ) (m : ℕ) :
    ContDiff ℝ (↑(⊤ : ℕ∞)) (directionalJet d H m) := by
  induction m with
  | zero => exact hH
  | succ m hm =>
    exact (ContinuousLinearMap.apply ℝ ℝ d).contDiff.comp
      (contDiff_infty_iff_fderiv.mp hm).2

private theorem hasDerivAt_affine_slice {H : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H) (b d : ℝ × ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => H (b + s • d)) (fderiv ℝ H (b + t • d) d) t := by
  have hLine : HasDerivAt (fun s : ℝ => b + s • d) d t := by
    simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add b
  exact ((hH.differentiable (by simp)) (b + t • d)).hasFDerivAt.comp_hasDerivAt t hLine

private theorem iteratedDeriv_affine_slice {H : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H) (b d : ℝ × ℝ) (m : ℕ) :
    iteratedDeriv m (fun t : ℝ => H (b + t • d)) = fun t => directionalJet d H m (b + t • d) := by
  induction m with
  | zero => simp only [iteratedDeriv_zero, directionalJet]
  | succ m hm =>
    rw [iteratedDeriv_succ, hm]
    funext t
    exact (hasDerivAt_affine_slice (contDiff_directionalJet hH d m) b d t).deriv

private theorem time_line (t z : ℝ) : (0, z) + t • ((1, 0) : ℝ × ℝ) = (t, z) := by
  apply Prod.ext
  · change 0 + t * 1 = t
    simp
  · change z + t * 0 = z
    simp

private theorem space_line (t z : ℝ) : (t, 0) + z • ((0, 1) : ℝ × ℝ) = (t, z) := by
  apply Prod.ext
  · change t + z * 0 = t
    simp
  · change 0 + z * 1 = z
    simp

/-- A smooth function of time and position whose spatial slices are periodic gives
an all-orders smooth curve of little Hölder profiles. -/
theorem exists_contDiff_littleHolder_of_jointly_smooth {L α : ℝ} {k : ℕ}
    {H : ℝ × ℝ → ℝ} (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H)
    (hPer : ∀ t : ℝ, Function.Periodic (fun z : ℝ => H (t, z)) L) :
    ∃ q : ℝ → LittleHolder L k α, ContDiff ℝ (↑(⊤ : ℕ∞)) q ∧
      ∀ t z : ℝ, liftCircle L (q t) z = H (t, z) := by
  let J (m : ℕ) := directionalJet ((1, 0) : ℝ × ℝ) H m
  have hJ (m : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (J m) := contDiff_directionalJet hH _ m
  have hTime (m : ℕ) (z : ℝ) :
      iteratedDeriv m (fun t : ℝ => H (t, z)) = fun t => J m (t, z) := by
    simpa only [time_line, J] using iteratedDeriv_affine_slice hH (0, z) (1, 0) m
  have hJPer (m : ℕ) (t : ℝ) : Function.Periodic (fun z : ℝ => J m (t, z)) L := by
    intro z
    have hEq : (fun s : ℝ => H (s, z + L)) = fun s => H (s, z) := funext fun s => hPer s z
    change J m (t, z + L) = J m (t, z)
    rw [← congrFun (hTime m (z + L)) t, hEq, congrFun (hTime m z) t]
  let P (m : ℕ) (t : ℝ) := profileOfPeriodic (fun z : ℝ => J m (t, z)) (hJPer m t)
  have hP (m : ℕ) (t : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (P m t)) := by
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z : ℝ => J m (t, z))
    exact (hJ m).comp (contDiff_const.prodMk contDiff_id)
  let q (m : ℕ) (t : ℝ) : LittleHolder L k α :=
    ⟨HolderProfile.ofContDiffSucc hL hα₀ hα₁ ((hP m t).of_le (by simp)),
      subset_closure (show ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (P m t)) from hP m t)⟩
  have hQ (m : ℕ) (t : ℝ) : liftCircle L (q m t) = fun z => J m (t, z) := rfl
  have hc (m : ℕ) : Continuous (q m) := by
    apply continuous_littleHolder_of_joint_jets hL hα₀ hα₁
    · intro t
      exact (hP m t).of_le (by simp)
    · intro i _
      have hSpace (p : ℝ × ℝ) : iteratedDeriv i (fun z : ℝ => J m (p.1, z)) p.2 =
          directionalJet (0, 1) (J m) i p := by
        obtain ⟨t, z⟩ := p
        simpa only [space_line] using congrFun
          (iteratedDeriv_affine_slice (hJ m) (t, 0) (0, 1) i) z
      simp_rw [hQ, hSpace]
      exact (contDiff_directionalJet (hJ m) (0, 1) i).continuous
  have hd (m : ℕ) (t z : ℝ) : HasDerivAt (fun s : ℝ => liftCircle L (q m s) z)
      (liftCircle L (q (m + 1) t) z) t := by
    simp_rw [hQ]
    simpa only [time_line, J, directionalJet] using
      hasDerivAt_affine_slice (hJ m) (0, z) (1, 0) t
  refine ⟨q 0, contDiff_of_continuous_lift_jets q hc hd 0, ?_⟩
  intro t z
  exact congrFun (hQ 0 t) z

end DropFormation.Manuscript.AppG.JointSmoothHolder
