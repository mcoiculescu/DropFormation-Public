import DropFormation.Definitions.LittleHolderEstimates
import DropFormation.Manuscript.AppG.ExteriorShift
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Smooth cutoff pullbacks in the little Hölder norm

Point evaluation separates periodic profiles. Integrating continuous Banach-valued
jets and evaluating the integral identifies the strong parameter derivative.
-/

namespace DropFormation.Manuscript.AppG.ExteriorShift

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-- Continuity of the candidate derivative in the little Hölder norm allows pointwise
identification of the strong derivative by the fundamental theorem of calculus. -/
theorem hasDerivAt_of_liftEval {L α : ℝ} {k : ℕ} {q p : ℝ → LittleHolder L k α}
    (hp : Continuous p) (h : ∀ a z : ℝ,
      HasDerivAt (fun b => liftCircle L (q b) z) (liftCircle L (p a) z) a) (a : ℝ) :
    HasDerivAt q (p a) a := by
  have hFTC (b : ℝ) : q b = q a + ∫ s in a..b, p s := by
    apply Subtype.ext
    apply Subtype.ext
    funext z
    obtain ⟨x, rfl⟩ := Quotient.exists_rep z
    let ev := liftEval L k α x
    change ev (q b) = ev (q a + ∫ s in a..b, p s)
    rw [map_add, ← ev.intervalIntegral_comp_comm (hp.intervalIntegrable a b)]
    have hInt : Continuous (fun s => ev (p s)) := ev.continuous.comp hp
    have hEv (t : ℝ) : HasDerivAt (fun s => ev (q s)) (ev (p t)) t := h t x
    have hScalar : (∫ s in a..b, ev (p s)) = ev (q b) - ev (q a) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hEv t) (hInt.intervalIntegrable a b)
    rw [hScalar]
    abel
  have hI := intervalIntegral.integral_hasDerivAt_right (hp.intervalIntegrable a a)
    (hp.stronglyMeasurableAtFilter volume (𝓝 a)) hp.continuousAt
  exact hI.const_add (q a) |>.congr_of_eventuallyEq (Eventually.of_forall hFTC)

/-- Smoothness of a scalar-parameter family follows from continuous little-Hölder jets
whose evaluations satisfy the successive pointwise derivative identities. -/
theorem contDiff_of_continuous_lift_jets {L α : ℝ} {k : ℕ}
    (q : ℕ → ℝ → LittleHolder L k α) (hc : ∀ m, Continuous (q m))
    (h : ∀ (m : ℕ) (a z : ℝ),
      HasDerivAt (fun b => liftCircle L (q m b) z) (liftCircle L (q (m + 1) a) z) a) :
    ∀ (m : ℕ), ContDiff ℝ (↑(⊤ : ℕ∞)) (q m) := by
  have hD (m : ℕ) (a : ℝ) := hasDerivAt_of_liftEval (hc (m + 1)) (h m) a
  have hDeriv (m : ℕ) : deriv (q m) = q (m + 1) := funext fun a => (hD m a).deriv
  have hFinite (n : ℕ) : ∀ m : ℕ, ContDiff ℝ (n : ℕ∞ω) (q m) := by
    induction n with
    | zero => exact fun m => contDiff_zero.mpr (hc m)
    | succ n ih =>
      intro m
      change ContDiff ℝ ((n : ℕ∞ω) + 1) (q m)
      rw [contDiff_succ_iff_deriv, hDeriv m]
      exact ⟨fun a => (hD m a).differentiableAt, by simp, ih (m + 1)⟩
  exact fun m => contDiff_infty.mpr fun n => hFinite n m

private theorem continuous_spatial_jet {H : ℝ × ℝ → ℝ}
    (hH : ContDiff ℝ (↑(⊤ : ℕ∞)) H) (j : ℕ) :
    Continuous (fun p : ℝ × ℝ => iteratedDeriv j (fun z : ℝ => H (p.1, z)) p.2) := by
  let I := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hFormula (p : ℝ × ℝ) :
      iteratedDeriv j (fun z : ℝ => H (p.1, z)) p.2 =
        iteratedFDeriv ℝ j H p (fun _ => I 1) := by
    let T (q : ℝ × ℝ) := H ((p.1, 0) + q)
    have hTranslate : ContDiff ℝ (j : ℕ∞ω) T :=
      (hH.of_le (by simp)).comp (contDiff_const.add contDiff_id)
    have hPair : (p.1, 0) + I p.2 = p := by ext <;> simp [I]
    have hComp : (fun z : ℝ => H (p.1, z)) = T ∘ I := by
      funext z
      simp [T, I]
    rw [hComp, iteratedDeriv_eq_iteratedFDeriv, I.iteratedFDeriv_comp_right hTranslate p.2 le_rfl,
      ContinuousMultilinearMap.compContinuousLinearMap_apply]
    change iteratedFDeriv ℝ j (fun q : ℝ × ℝ => H ((p.1, 0) + q)) (I p.2) _ = _
    rw [iteratedFDeriv_comp_add_left, hPair]
  simp_rw [hFormula]
  exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin j => ℝ × ℝ) ℝ
    (fun _ => I 1)).continuous.comp (hH.continuous_iteratedFDeriv (by simp))

/-- Joint continuity of the spatial jets through order \(k+1\) supplies
continuity of a curve in the little Hölder metric. -/
theorem continuous_littleHolder_of_joint_jets {L α : ℝ} {k : ℕ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    {q : ℝ → LittleHolder L k α}
    (hSpace : ∀ a, ContDiff ℝ (k + 1 : ℕ) (liftCircle L (q a).val.val))
    (hJets : ∀ j ≤ k + 1, Continuous (fun p : ℝ × ℝ =>
      iteratedDeriv j (liftCircle L (q p.1).val.val) p.2)) :
    Continuous q := by
  rw [continuous_iff_continuousAt]
  intro a₀
  apply Metric.continuousAt_iff'.2
  intro ε hε
  let D : ℝ := (k : ℝ) + 3
  have hD : 0 < D := by dsimp [D]; positivity
  let M : ℝ := (ε / 2) / D
  have hM : 0 < M := div_pos (half_pos hε) hD
  have hDM : D * M = ε / 2 := by dsimp only [M]; rw [mul_comm, div_mul_cancel₀ _ hD.ne']
  let P := Icc (a₀ - 1) (a₀ + 1) ×ˢ Icc (0 : ℝ) L
  have hP : IsCompact P := isCompact_Icc.prod isCompact_Icc
  have a₀mem : a₀ ∈ Icc (a₀ - 1) (a₀ + 1) :=
    ⟨sub_le_self _ zero_le_one, le_add_of_nonneg_right zero_le_one⟩
  have hNear (j : ℕ) (hj : j ≤ k + 1) :
      ∀ᶠ a in 𝓝 a₀, ∀ z : ℝ,
        |circleJet L j (q a).val.val z - circleJet L j (q a₀).val.val z| ≤ M := by
    have hCont : Continuous (fun p : ℝ × ℝ => circleJet L j (q p.1).val.val p.2) := hJets j hj
    obtain ⟨δ, hδ, hUC⟩ := Metric.uniformContinuousOn_iff.mp
      (hP.uniformContinuousOn_of_continuous hCont.continuousOn) M hM
    have hI : Icc (a₀ - 1) (a₀ + 1) ∈ 𝓝 a₀ :=
      Icc_mem_nhds (sub_lt_self _ zero_lt_one) (lt_add_of_pos_right _ zero_lt_one)
    filter_upwards [hI, Metric.ball_mem_nhds a₀ hδ] with a ha had z
    let r := toIcoMod hL 0 z
    have hr : r ∈ Icc 0 L := Ico_subset_Icc_self (toIcoMod_mem_Ico' hL z)
    have hz : r + toIcoDiv hL 0 z • L = z := toIcoMod_add_toIcoDiv_zsmul hL 0 z
    have hs (s : ℝ) : circleJet L j (q s).val.val z = circleJet L j (q s).val.val r := by
      conv_lhs => rw [← hz]
      exact (circleJet_periodic L j (q s).val.val).zsmul (toIcoDiv hL 0 z) r
    have hd : dist (a, r) (a₀, r) < δ := by
      rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      exact had
    have hb := hUC (a, r) (show (a, r) ∈ P from ⟨ha, hr⟩)
      (a₀, r) (show (a₀, r) ∈ P from ⟨a₀mem, hr⟩) hd
    change dist (circleJet L j (q a).val.val r) (circleJet L j (q a₀).val.val r) < M at hb
    rw [hs a, hs a₀]
    simpa only [Real.dist_eq] using hb.le
  have hAll : ∀ᶠ a in 𝓝 a₀, ∀ i : Fin (k + 2), ∀ z : ℝ,
      |circleJet L i (q a).val.val z - circleJet L i (q a₀).val.val z| ≤ M :=
    Filter.eventually_all.mpr (fun i => hNear i (Nat.lt_succ_iff.mp i.isLt))
  filter_upwards [hAll] with a ha
  have ha' (j : ℕ) (hj : j ≤ k + 1) (z : ℝ) :
      |circleJet L j (q a).val.val z - circleJet L j (q a₀).val.val z| ≤ M :=
    ha ⟨j, Nat.lt_succ_iff.mpr hj⟩ z
  have hED : holderEDist L k α (q a).val.val (q a₀).val.val ≤ ENNReal.ofReal (D * M) :=
    holderEDist_le_of_jet_bounds hα₀ hα₁ (hSpace a) (hSpace a₀) hM.le ha'
  change dist (q a).val (q a₀).val < ε
  rw [holderProfile_dist]
  calc
    _ ≤ (ENNReal.ofReal (D * M)).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hED
    _ = D * M := ENNReal.toReal_ofReal (mul_nonneg hD.le hM.le)
    _ = ε / 2 := hDM
    _ < ε := half_lt_self hε

/-- The local cutoff pullback of a smooth periodic profile is a smooth curve
with values in the little Hölder space. -/
theorem exists_contDiff_littleHolder_cutoffShift {L α : ℝ} {k : ℕ} {f ψ : ℝ → ℝ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hfP : Function.Periodic f L) (hψP : Function.Periodic ψ L) :
    ∃ g : ℝ → LittleHolder L k α, ContDiff ℝ (↑(⊤ : ℕ∞)) g ∧
      ∀ a z : ℝ, liftCircle L (g a) z = f (z + a * ψ z) := by
  let J (m : ℕ) (p : ℝ × ℝ) := ψ p.2 ^ m * iteratedDeriv m f (p.2 + p.1 * ψ p.2)
  have hfJets (m : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (iteratedDeriv m f) := by
    rw [iteratedDeriv_eq_iterate]
    exact ContDiff.iterate_deriv m hf
  have hJ (m : ℕ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (J m) := by
    have hψ₂ : ContDiff ℝ (↑(⊤ : ℕ∞)) (fun p : ℝ × ℝ => ψ p.2) :=
      hψ.comp contDiff_snd
    exact (hψ₂.pow m).mul ((hfJets m).comp (contDiff_snd.add (contDiff_fst.mul hψ₂)))
  have hPerJet (m : ℕ) : Function.Periodic (iteratedDeriv m f) L := by
    have hShift : (fun z => f (z + L)) = f := funext hfP
    intro z
    have hD := congrFun (iteratedDeriv_comp_add_const m f L) z
    rw [hShift] at hD
    exact hD.symm
  have hPer (m : ℕ) (a : ℝ) : Function.Periodic (fun z => J m (a,z)) L := by
    intro z
    change ψ (z + L) ^ m * iteratedDeriv m f (z + L + a * ψ (z + L)) = _
    rw [hψP z, show z + L + a * ψ z = z + a * ψ z + L by ring, hPerJet m (z + a * ψ z)]
  let P (m : ℕ) (a : ℝ) := profileOfPeriodic (fun z => J m (a,z)) (hPer m a)
  have hP (m : ℕ) (a : ℝ) : ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (P m a)) := by
    change ContDiff ℝ (↑(⊤ : ℕ∞)) (fun z => J m (a,z))
    exact (hJ m).comp (contDiff_const.prodMk contDiff_id)
  let q (m : ℕ) (a : ℝ) : LittleHolder L k α :=
    ⟨HolderProfile.ofContDiffSucc hL hα₀ hα₁ ((hP m a).of_le (by simp)),
      subset_closure (show ContDiff ℝ (↑(⊤ : ℕ∞)) (liftCircle L (P m a)) from hP m a)⟩
  have hQ (m : ℕ) (a : ℝ) : liftCircle L (q m a) = fun z => J m (a,z) := rfl
  have hc (m : ℕ) : Continuous (q m) := by
    apply continuous_littleHolder_of_joint_jets hL hα₀ hα₁
    · intro a
      rw [hQ]
      exact (hJ m).of_le (by simp) |>.comp (contDiff_const.prodMk contDiff_id)
    · intro i _
      simp_rw [hQ]
      exact continuous_spatial_jet (hJ m) i
  have hD (m : ℕ) (a z : ℝ) : HasDerivAt (fun b => liftCircle L (q m b) z)
      (liftCircle L (q (m + 1) a) z) a := by
    simp_rw [hQ]
    have hPhase : HasDerivAt (fun b : ℝ => z + b * ψ z) (ψ z) a := by
      simpa using ((hasDerivAt_id a).mul_const (ψ z)).const_add z
    have hNext : HasDerivAt (iteratedDeriv m f)
        (iteratedDeriv (m + 1) f (z + a * ψ z)) (z + a * ψ z) := by
      rw [iteratedDeriv_succ]
      exact ((hfJets m).differentiable (by simp) _).hasDerivAt
    have hChain : HasDerivAt (fun b => J m (b,z))
        (ψ z ^ m * (ψ z * iteratedDeriv (m + 1) f (z + a * ψ z))) a := by
      simpa only [J, Function.comp_apply, smul_eq_mul] using
        (hNext.scomp a hPhase).const_mul (ψ z ^ m)
    simpa only [J, pow_succ, mul_assoc] using hChain
  refine ⟨q 0, contDiff_of_continuous_lift_jets q hc hD 0, ?_⟩
  intro a z
  simp [hQ, J]

/-- A curve that locally agrees with the cutoff pullback is smooth in the little Hölder norm. -/
theorem contDiffAt_littleHolder_cutoffShift {L α : ℝ} {k : ℕ} {f ψ : ℝ → ℝ}
    {g : ℝ → LittleHolder L k α} {a₀ : ℝ}
    (hL : 0 < L) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hψ : ContDiff ℝ (↑(⊤ : ℕ∞)) ψ)
    (hfP : Function.Periodic f L) (hψP : Function.Periodic ψ L)
    (hShift : ∀ᶠ a in 𝓝 a₀, ∀ z : ℝ, liftCircle L (g a) z = f (z + a * ψ z)) :
    ContDiffAt ℝ (↑(⊤ : ℕ∞)) g a₀ := by
  obtain ⟨q, hq, hValue⟩ :=
    exists_contDiff_littleHolder_cutoffShift (k := k) hL hα₀ hα₁ hf hψ hfP hψP
  apply hq.contDiffAt.congr_of_eventuallyEq
  filter_upwards [hShift] with a ha
  apply Subtype.ext
  apply Subtype.ext
  funext z
  obtain ⟨x, rfl⟩ := Quotient.exists_rep z
  exact (ha x).trans (hValue a x).symm

end DropFormation.Manuscript.AppG.ExteriorShift
