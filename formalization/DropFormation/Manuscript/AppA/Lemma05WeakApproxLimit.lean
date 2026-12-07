import DropFormation.Manuscript.AppA.Lemma05CurvedApriori
import DropFormation.Manuscript.AppA.Lemma05WeakApprox

/-! Compactness of eventually regular representatives of the mixed cap solves. -/

namespace DropFormation.Manuscript.AppA.Lemma05WeakApproxLimit

open Filter MeasureTheory Metric Set
open Lemma05Statement Lemma05HalfSpaceTraction Lemma05WeakApprox
open scoped ENNReal Topology

noncomputable section

/-- A fixed half-ball compactness estimate applies when the uniform bound
holds on representatives only from some index onward. -/
theorem halfBall_holderData_of_eventually_ae_eq_tendsto_L2
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r R β : ℝ} (hr : 0 < r) (hrR : r < R) (hβ₀ : 0 < β) (hβ₁ : β < 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {f_n : ℕ → Cartesian → F} {f : Cartesian → F} {B : ℝ},
        let S := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) R
        let V := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r
        (∀ᶠ n in atTop, ∃ g : Cartesian → F,
          g =ᵐ[volume.restrict S] f_n n ∧ Lemma05Statement.HolderData S g k β B) →
        MemLp f 2 (volume.restrict S) →
        Tendsto (fun n => eLpNorm (fun x => f_n n x - f x) 2 (volume.restrict S)) atTop (𝓝 0) →
        ∃ g : Cartesian → F, g =ᵐ[volume.restrict V] f ∧
          Lemma05Statement.HolderData V g k β (C * B) := by
  classical
  obtain ⟨C, hC, hCompact⟩ := Lemma05WeakApprox.halfBall_holderData_of_tendsto_L2
    (F := F) hr hrR hβ₀ hβ₁ k
  refine ⟨C, hC, ?_⟩
  intro f_n f B S V hHolder hf hTend
  obtain ⟨N, hN⟩ := eventually_atTop.mp hHolder
  have hB : 0 ≤ B := by
    obtain ⟨g, _, hg⟩ := hN N le_rfl
    exact Lemma05ClosedPatchAlgebra.holderBudget_nonneg hg.choose_spec
  let v : ℕ → Cartesian → F := fun n => if hn : N ≤ n then (hN n hn).choose else 0
  have hV (n : ℕ) : Lemma05Statement.HolderData S (v n) k β B := by
    by_cases hn : N ≤ n
    · simpa only [v, dite_eq_left hn] using (hN n hn).choose_spec.2
    · simpa only [v, dite_eq_right hn] using Lemma05CurvedFlattening.holderData_mono
        (Lemma05CurvedFlattening.holderData_zero
          (Lemma05HalfSpaceTraction.isOpen_halfSpace.inter isOpen_ball : IsOpen S) k) hB
  have hEv : ∀ᶠ n in atTop, eLpNorm (fun x => f_n n x - f x) 2 (volume.restrict S) =
      eLpNorm (fun x => v n x - f x) 2 (volume.restrict S) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    exact eLpNorm_congr_ae (((hN n hn).choose_spec.1.symm).mono fun x hx => by
      change f_n n x - f x = v n x - f x
      rw [show v n x = (hN n hn).choose x by simp [v, hn], hx])
  exact hCompact hV hf (hTend.congr' hEv)

/-- Restricted (L^2) convergence of representatives follows from norm
convergence of the (L^2) classes on the whole cap. -/
theorem tendsto_eLpNorm_sub_of_tendsto_Lp {F : Type}
    [NormedAddCommGroup F] {μ ν : Measure Cartesian} (hνμ : ν ≤ μ)
    {u_n : ℕ → Lp F 2 μ} {u : Lp F 2 μ} (hTend : Tendsto u_n atTop (𝓝 u)) :
    Tendsto (fun n => eLpNorm (fun x => u_n n x - u x) 2 ν) atTop (𝓝 0) := by
  have hWhole : Tendsto (fun n => eLpNorm (fun x => u_n n x - u x) 2 μ) atTop (𝓝 0) := by
    have hNorm : Tendsto (fun n => ‖u_n n - u‖) atTop (𝓝 0) := by
      simpa using (hTend.sub (tendsto_const_nhds (x := u))).norm
    have hEq (n : ℕ) : ENNReal.ofReal ‖u_n n - u‖ = eLpNorm (fun x => u_n n x - u x) 2 μ := by
      rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
      exact eLpNorm_congr_ae (Lp.coeFn_sub _ _)
    simpa only [Function.comp_def, ENNReal.ofReal_zero, hEq] using
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp hNorm
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hWhole
    (fun _ => zero_le) (fun _ => eLpNorm_mono_measure _ hνμ)

/-- A volume-preserving injective chart into a subdomain bounds the physical
(L^2) norm by the norm over the larger flat cap. -/
theorem l2Norm_comp_le_of_measurePreserving {F : Type} [NormedAddCommGroup F]
    {Q S U : Set Cartesian} {T : Cartesian → Cartesian} {g : Cartesian → F}
    (hS : S ⊆ U)
    (hMP : MeasurePreserving T (volume.restrict Q) (volume.restrict S))
    (hg : MemLp g 2 (volume.restrict U)) :
    Lemma05Statement.l2Norm Q (g ∘ T) ≤ Lemma05Statement.l2Norm U g := by
  have hMeas := Measure.restrict_mono hS (le_refl (volume : Measure Cartesian))
  unfold Lemma05Statement.l2Norm
  rw [eLpNorm_comp_measurePreserving (hg.mono_measure hMeas).aestronglyMeasurable hMP]
  exact ENNReal.toReal_mono hg.2.ne (eLpNorm_mono_measure g hMeas)

/-- Exact a.e. identification on a smaller chart where a scalar cutoff is one,
using the measure-preserving map of that chart into the cap. -/
theorem eventuallyEq_pull_cutoff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q S U : Set Cartesian} {T T' : Cartesian → Cartesian}
    {g u : Cartesian → F} {χ : Cartesian → ℝ}
    (hS : S ⊆ U)
    (hMP : MeasurePreserving T (volume.restrict Q) (volume.restrict S))
    (hInv : Function.LeftInverse T' T)
    (hχ : EqOn χ 1 S)
    (hMeas : MeasurableSet Q) (hMap : MapsTo T Q S)
    (hCutoff : g =ᵐ[volume.restrict U] fun z => χ z • u (T' z)) :
    g ∘ T =ᵐ[volume.restrict Q] u := by
  have hEq := hMP.quasiMeasurePreserving.ae_eq_comp (ae_restrict_of_ae_restrict_of_subset hS hCutoff)
  filter_upwards [hEq, ae_restrict_mem hMeas] with y hy hyQ
  change g (T y) = _
  change g (T y) = χ (T y) • u (T' (T y)) at hy
  rw [hy, hχ (hMap hyQ), Pi.one_apply, one_smul, hInv]

/-- Flatten an eventually Hölder-bounded sequence of physical representatives
onto one half-ball and use its strong (L^2) limit there. The physical
domains may depend on the sequence index. -/
theorem halfBall_holderData_of_tendsto_physical_pullbacks
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r R β K : ℝ} (hr : 0 < r) (hrR : r < R) (hβ₀ : 0 < β) (hβ₁ : β < 1)
    (hK : 0 ≤ K) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {Q : ℕ → Set Cartesian} {φ : ℕ → Cartesian → Cartesian}
        {u_n : ℕ → Cartesian → F} {u : Cartesian → F} {B : ℝ},
        let S := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) R
        let V := Lemma05HalfSpaceTraction.halfSpace ∩ ball (0 : Cartesian) r
        (∀ᶠ n in atTop, MapsTo (φ n) S (Q n) ∧
          Lemma05Statement.HolderData S (φ n) (max 1 k) β K ∧
          Measure.QuasiMeasurePreserving (φ n) (volume.restrict S) (volume.restrict (Q n))) →
        (∀ᶠ n in atTop, ∃ ur : Cartesian → F, ur =ᵐ[volume.restrict (Q n)] u_n n ∧
          Lemma05Statement.HolderData (Q n) ur k β B) →
        MemLp u 2 (volume.restrict S) →
        Tendsto (fun n => eLpNorm (fun x => u_n n (φ n x) - u x) 2 (volume.restrict S)) atTop (𝓝 0) →
        ∃ ur : Cartesian → F, ur =ᵐ[volume.restrict V] u ∧
          Lemma05Statement.HolderData V ur k β (C * B) := by
  obtain ⟨C_comp, hC_comp, hComp⟩ :=
    Lemma05CurvedFlattening.holderData_comp (E := Cartesian) (V := Cartesian)
      k β K hβ₀.le hβ₁.le hK
  obtain ⟨C_limit, hC_limit, hLimit⟩ :=
    halfBall_holderData_of_eventually_ae_eq_tendsto_L2 (F := F) hr hrR hβ₀ hβ₁ k
  refine ⟨C_limit * C_comp, mul_nonneg hC_limit hC_comp, ?_⟩
  intro Q φ u_n u B S V hΦ hRep hu hT
  have hConvS : Convex ℝ S := Lemma05CurvedFlattening.convex_flatQ R
  have hFlat : ∀ᶠ n in atTop, ∃ ur : Cartesian → F,
      ur =ᵐ[volume.restrict S] (u_n n ∘ φ n) ∧ Lemma05Statement.HolderData S ur k β (C_comp * B) := by
    filter_upwards [hΦ, hRep] with n hMap hU
    obtain ⟨hMaps, hJets, hMP⟩ := hMap
    obtain ⟨ur, hu, hJ⟩ := hU
    exact ⟨ur ∘ φ n, hMP.ae_eq_comp hu, hComp hConvS hMaps hJets hJ⟩
  rw [mul_assoc]
  exact hLimit hFlat hu hT

/-- The zero-budget case of a local weak estimate is represented by the zero
function. This avoids adding a constant to a homogeneous estimate. -/
theorem zero_holderRepresentative_of_l2Norm_zero {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q V : Set Cartesian} (hV : IsOpen V) (hVQ : V ⊆ Q)
    {u : Cartesian → F} (hu : MemLp u 2 (volume.restrict Q))
    (hZero : Lemma05Statement.l2Norm Q u = 0) (k : ℕ) (β : ℝ) :
    (0 : Cartesian → F) =ᵐ[volume.restrict V] u ∧
      Lemma05Statement.HolderData V (0 : Cartesian → F) k β 0 := by
  have hNormZero : eLpNorm u 2 (volume.restrict Q) = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).mp hZero with h | h
    · exact h
    · exact (hu.2.ne h).elim
  have hAe :=
    (eLpNorm_eq_zero_iff hu.aestronglyMeasurable (by norm_num : (2 : ℝ≥0∞) ≠ 0)).mp hNormZero
  exact ⟨ae_restrict_of_ae_restrict_of_subset hVQ hAe.symm,
    Lemma05CurvedFlattening.holderData_zero hV k⟩


/-- A cutoff of modulus at most one cannot increase the (L^2) norm under
a volume-preserving reparametrization of a cap. -/
theorem l2Norm_cutoff_comp_le {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Q S U : Set Cartesian} {T : Cartesian → Cartesian} {u v : Cartesian → F} {χ : Cartesian → ℝ}
    (hS : S ⊆ U)
    (hMP : MeasurePreserving T (volume.restrict Q) (volume.restrict S))
    (hu : MemLp u 2 (volume.restrict U))
    (hCutoff : v =ᵐ[volume.restrict Q] fun z => χ z • u (T z))
    (hχ : ∀ᵐ z ∂volume.restrict Q, ‖χ z‖ ≤ 1) :
    Lemma05Statement.l2Norm Q v ≤ Lemma05Statement.l2Norm U u := by
  have hMem : MemLp (u ∘ T) 2 (volume.restrict Q) :=
    (hu.mono_measure (Measure.restrict_mono hS le_rfl)).comp_measurePreserving hMP
  refine le_trans ?_ (l2Norm_comp_le_of_measurePreserving hS hMP hu)
  unfold Lemma05Statement.l2Norm
  rw [eLpNorm_congr_ae hCutoff]
  apply ENNReal.toReal_mono hMem.2.ne
  apply eLpNorm_mono_ae
  filter_upwards [hχ] with z hz
  change ‖χ z • u (T z)‖ ≤ ‖u (T z)‖
  rw [norm_smul]
  exact mul_le_of_le_one_left (norm_nonneg _) hz

/-- Along strong norm convergence the sum of the two norms is eventually at
most twice any positive upper bound for the limiting sum. -/
theorem eventually_norm_pair_le {F H : Type} [NormedAddCommGroup F] [NormedAddCommGroup H]
    {u_n : ℕ → F} {p_n : ℕ → H} {u : F} {p : H} {D : ℝ}
    (hu : Tendsto u_n atTop (𝓝 u)) (hp : Tendsto p_n atTop (𝓝 p))
    (hD : 0 < D) (hBound : ‖u‖ + ‖p‖ ≤ D) :
    ∀ᶠ n in atTop, ‖u_n n‖ + ‖p_n n‖ ≤ 2 * D := by
  have hT := hu.norm.add hp.norm
  exact (hT.eventually (Iio_mem_nhds (show ‖u‖ + ‖p‖ < 2 * D by linarith))).mono fun _ hn => hn.le


/-- Use ambient convexity for the chart's lower jets and target convexity
for the field's lower jets. The physical source patch may have a curved wall. -/
theorem holderData_comp_of_convex_ambient
    {E V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    (k : ℕ) (β K : ℝ) (hβ₀ : 0 ≤ β) (hβ₁ : β ≤ 1) (hK : 0 ≤ K) :
    ∃ C ≥ 0, ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      {S P : Set E} {W : Set V}, IsOpen S → S ⊆ P →
      Convex ℝ P → Convex ℝ W →
      ∀
      {φ : E → V} {g : V → F} {B : ℝ},
      Continuous φ → MapsTo φ S W →
      Lemma05Statement.HolderData P φ (max 1 k) β K →
      Lemma05Statement.HolderData W g k β B →
      Lemma05Statement.HolderData S (g ∘ φ) k β (C * B) := by
  obtain ⟨C, hC, hComp⟩ := Lemma05CurvedFlattening.holderData_comp_lip
    (E := E) (V := V) k β K K hβ₀ hβ₁ hK hK
  refine ⟨C, hC, ?_⟩
  intro F _ _ S P W hS hSP hP hW φ g B hCont hMap hΦ hg
  obtain ⟨J, hJ⟩ := hΦ
  exact hComp hW (J.restrict hS hSP) hCont.continuousOn hMap
    (Lemma05CurvedFlattening.lipJetBound_restrict hS hSP
      (Lemma05CurvedFlattening.lipJetBound_of_convex hP J hJ)) hg

/-- A sequence Cauchy in the full Hölder norm on the common flat patch has
a little Hölder weak limit on a smaller patch when the approximants are little Hölder. -/
theorem halfBall_littleLimit_of_holderData_cauchy {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {r R β : ℝ} (hr : 0 < r) (hrR : r < R)
    (hβ₀ : 0 < β) (hβ₁ : β < 1) {k : ℕ} {B : ℝ}
    {g_n : ℕ → Cartesian → F} {g : Cartesian → F}
    (hHold : ∀ n, HolderData (halfSpace ∩ ball (0 : Cartesian) R) (g_n n) k β B)
    (hLittle : ∀ n, LittleData (halfSpace ∩ ball (0 : Cartesian) R) (g_n n) k β)
    (hCauchy : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∀ m ≥ N,
      HolderData (halfSpace ∩ ball (0 : Cartesian) R) (fun x => g_n n x - g_n m x) k β ε)
    (hg : MemLp g 2 (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R)))
    (hL2 : Tendsto (fun n => eLpNorm (fun x => g_n n x - g x) 2
        (volume.restrict (halfSpace ∩ ball (0 : Cartesian) R))) atTop (𝓝 0)) :
    ∃ (gr : Cartesian → F) (Br : ℝ),
      gr =ᵐ[volume.restrict (halfSpace ∩ ball (0 : Cartesian) r)] g ∧
      HolderData (halfSpace ∩ ball (0 : Cartesian) r) gr k β Br ∧
      LittleData (halfSpace ∩ ball (0 : Cartesian) r) gr k β := by
  let Q := halfSpace ∩ ball (0 : Cartesian) R
  let V := halfSpace ∩ ball (0 : Cartesian) r
  have hVOpen : IsOpen V := isOpen_halfSpace.inter isOpen_ball
  have hQOpen : IsOpen Q := isOpen_halfSpace.inter isOpen_ball
  have hQBound : Bornology.IsBounded Q := isBounded_ball.subset inter_subset_right
  have hSub : V ⊆ Q := inter_subset_inter_right halfSpace (ball_subset_ball hrR.le)
  obtain ⟨C, hC, hLimit⟩ := halfBall_holderData_of_tendsto_L2 (F := F) hr hrR hβ₀ hβ₁ k
  obtain ⟨gr, hgr_ae, hgr⟩ := hLimit hHold hg hL2
  refine ⟨gr, C * B, hgr_ae, hgr, Lemma05CurvedApriori.littleData_of_holder_approx hgr ?_⟩
  intro ε hε
  let δ : ℝ := ε / (C + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨N, hN⟩ := hCauchy δ hδ
  let d_n : ℕ → Cartesian → F := fun n x => g_n (n + N) x - g_n N x
  let d : Cartesian → F := fun x => g x - g_n N x
  have hd_n : ∀ n, HolderData Q (d_n n) k β δ :=
    fun n => hN (n + N) (Nat.le_add_left N n) N le_rfl
  have hd : MemLp d 2 (volume.restrict Q) :=
    hg.sub (memLp_of_holderData hQOpen hQBound (hHold N))
  have hTend : Tendsto (fun n => eLpNorm (fun x => d_n n x - d x) 2
      (volume.restrict Q)) atTop (𝓝 0) := by
    refine (hL2.comp (tendsto_add_atTop_nat N)).congr fun n => ?_
    have hDiff : (fun x => d_n n x - d x) = fun x => g_n (n + N) x - g x := by
      funext x
      dsimp only [d_n, d]
      abel
    change eLpNorm (fun x => g_n (n + N) x - g x) 2 (volume.restrict Q) = _
    rw [hDiff]
  obtain ⟨dr, hdr_ae, hdr⟩ := hLimit hd_n hd hTend
  have hrep_ae : dr =ᵐ[volume.restrict V] (fun x => gr x - g_n N x) := by
    filter_upwards [hdr_ae, hgr_ae] with x hx hy
    exact hx.trans (congrArg (fun v => v - g_n N x) hy.symm)
  have hrep : EqOn dr (fun x => gr x - g_n N x) V :=
    Measure.eqOn_open_of_ae_eq hrep_ae hVOpen hdr.choose.contDiffOn.continuousOn
      (hgr.choose.contDiffOn.continuousOn.sub ((hHold N).choose.contDiffOn.continuousOn.mono hSub))
  have hBound : C * δ ≤ ε :=
    calc C * δ ≤ (C + 1) * δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = ε := by dsimp only [δ]; field_simp
  exact ⟨g_n N, Lemma05CurvedFlattening.littleData_restrict hVOpen hSub (hLittle N),
    Lemma05CurvedFlattening.holderData_mono (Lemma05CurvedFlattening.holderData_congr hrep hdr) hBound⟩

/-- Uniform convergence plus a common little-`β` modulus implies convergence in the
`β`-Hölder seminorm. -/
theorem eventually_norm_sub_increment_le_of_uniform_and_equiLittle
    {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    (S : Set X) (β : ℝ) (hβ : 0 ≤ β)
    (f : ℕ → X → E) (g : X → E)
    (hmod : ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧
      (∀ n x y, x ∈ S → y ∈ S → dist x y < δ →
        ‖f n x - f n y‖ ≤ η * dist x y ^ β) ∧
      (∀ x y, x ∈ S → y ∈ S → dist x y < δ →
        ‖g x - g y‖ ≤ η * dist x y ^ β))
    (hunif : ∀ τ : ℝ, 0 < τ → ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ S,
      ‖f n x - g x‖ ≤ τ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ x y, x ∈ S → y ∈ S →
      ‖(f n x - g x) - (f n y - g y)‖ ≤ ε * dist x y ^ β := by
  intro ε hε
  obtain ⟨δ, hδ, hmodf, hmodg⟩ := hmod (ε / 4) (by linarith)
  let τ := ε * δ ^ β / 4
  have hτ : 0 < τ := by
    dsimp [τ]
    exact div_pos (mul_pos hε (Real.rpow_pos_of_pos hδ _)) (by norm_num)
  obtain ⟨N, hN⟩ := hunif τ hτ
  refine ⟨N, fun n hn x y hx hy => ?_⟩
  let d := dist x y
  by_cases hnear : d < δ
  · have hincf := hmodf n x y hx hy hnear
    have hincg := hmodg x y hx hy hnear
    calc
      ‖(f n x - g x) - (f n y - g y)‖
          = ‖(f n x - f n y) - (g x - g y)‖ := by abel_nf
      _ ≤ ‖f n x - f n y‖ + ‖g x - g y‖ := norm_sub_le _ _
      _ ≤ (ε / 4) * d ^ β + (ε / 4) * d ^ β := add_le_add hincf hincg
      _ ≤ ε * d ^ β := by
        have hp : 0 ≤ d ^ β := Real.rpow_nonneg (dist_nonneg) _
        nlinarith [mul_nonneg (by linarith : 0 ≤ ε / 2) hp]
  · have hδd : δ ≤ d := le_of_not_gt hnear
    have hdβ : δ ^ β ≤ d ^ β := Real.rpow_le_rpow (le_of_lt hδ) hδd hβ
    have hfx := hN n hn x hx
    have hfy := hN n hn y hy
    calc
      ‖(f n x - g x) - (f n y - g y)‖
          = ‖(f n x - g x) - (f n y - g y)‖ := rfl
      _ ≤ ‖f n x - g x‖ + ‖f n y - g y‖ := norm_sub_le _ _
      _ ≤ τ + τ := add_le_add hfx hfy
      _ = (ε / 2) * δ ^ β := by dsimp [τ]; ring
      _ ≤ ε * d ^ β := by
        have hpow : 0 ≤ d ^ β := Real.rpow_nonneg (dist_nonneg) _
        nlinarith [mul_le_mul_of_nonneg_left hdβ (by positivity : 0 ≤ ε / 2)]



section L2Cauchy

variable {V : Type*} [NormedAddCommGroup V]

/-- Generic $L^2(S)$ Cauchy bound from `eLpNorm` convergence to `0` in `ℝ≥0∞`,
proved directly in `ℝ≥0∞` prior to applying `ENNReal.toReal_mono`. -/
theorem l2Norm_cauchy_of_tendsto_eLpNorm
    (S : Set Cartesian) (g : ℕ → Cartesian → V) (u : Cartesian → V)
    (hg : ∀ n, MemLp (g n) 2 (volume.restrict S))
    (hu : MemLp u 2 (volume.restrict S))
    (hconv : Tendsto (fun n : ℕ => eLpNorm (fun x => g n x - u x) 2 (volume.restrict S))
      atTop (𝓝 0)) :
    ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ m ≥ N, l2Norm S (fun x => g n x - g m x) ≤ ε := by
  let μ : Measure Cartesian := volume.restrict S
  intro ε hε
  have hε_half : (0 : ℝ) < ε / 2 := half_pos hε
  have hc : (0 : ℝ≥0∞) < ENNReal.ofReal (ε / 2) := ENNReal.ofReal_pos.mpr hε_half
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hconv (isOpen_Iio.mem_nhds hc))
  refine ⟨N, fun n hn m hm => ?_⟩
  have hn_lt : eLpNorm (fun x => g n x - u x) 2 μ < ENNReal.ofReal (ε / 2) := hN n hn
  have hm_lt : eLpNorm (fun x => g m x - u x) 2 μ < ENNReal.ofReal (ε / 2) := hN m hm
  have h_decomp : (fun x => g n x - g m x) = (fun x => (g n x - u x) + (u x - g m x)) :=
    funext fun x => (sub_add_sub_cancel (g n x) (u x) (g m x)).symm
  have h_tri :
      eLpNorm (fun x => g n x - g m x) 2 μ ≤
        eLpNorm (fun x => g n x - u x) 2 μ + eLpNorm (fun x => u x - g m x) 2 μ := by
    rw [h_decomp]
    exact eLpNorm_add_le ((hg n).sub hu).aestronglyMeasurable
      (hu.sub (hg m)).aestronglyMeasurable one_le_two
  have h_symm :
      eLpNorm (fun x => u x - g m x) 2 μ = eLpNorm (fun x => g m x - u x) 2 μ := by
    have h_neg : (fun x => u x - g m x) = -(fun x => g m x - u x) :=
      funext fun x => (neg_sub (g m x) (u x)).symm
    rw [h_neg, eLpNorm_neg]
  have h_bound_ennreal : eLpNorm (fun x => g n x - g m x) 2 μ ≤ ENNReal.ofReal ε := by
    calc
      eLpNorm (fun x => g n x - g m x) 2 μ
          ≤ eLpNorm (fun x => g n x - u x) 2 μ + eLpNorm (fun x => u x - g m x) 2 μ := h_tri
      _ = eLpNorm (fun x => g n x - u x) 2 μ + eLpNorm (fun x => g m x - u x) 2 μ := by
          rw [h_symm]
      _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
          add_le_add (le_of_lt hn_lt) (le_of_lt hm_lt)
      _ = ENNReal.ofReal (ε / 2 + ε / 2) :=
          (ENNReal.ofReal_add hε_half.le hε_half.le).symm
      _ = ENNReal.ofReal ε := by rw [add_halves]
  have h_real : l2Norm S (fun x => g n x - g m x) ≤ (ENNReal.ofReal ε).toReal :=
    ENNReal.toReal_mono ENNReal.ofReal_ne_top h_bound_ennreal
  simpa only [ENNReal.toReal_ofReal hε.le] using h_real

/-- Congruence of `l2Norm` under a.e. equality on `S`. -/
theorem l2Norm_congr_ae (S : Set Cartesian) {f₁ f₂ : Cartesian → V}
    (h : f₁ =ᵐ[volume.restrict S] f₂) :
    l2Norm S f₁ = l2Norm S f₂ :=
  congrArg ENNReal.toReal (eLpNorm_congr_ae h)

end L2Cauchy
end

end DropFormation.Manuscript.AppA.Lemma05WeakApproxLimit
