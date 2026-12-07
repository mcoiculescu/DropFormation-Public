import DropFormation.Manuscript.AppG.Prop01Assembly
import DropFormation.Manuscript.S02.Prop01
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

/-!
# The normalized Stokes state for Proposition G.1

Proposition 2.1 supplies the transported labels. The normalized axial flux
and the order of the label map give joint continuity of the state on the
positive time interval.
-/

namespace DropFormation.Manuscript.AppG.Prop01StokesState

open Filter MeasureTheory Set
open scoped Topology
open Prop01Assembly Prop01LabelLift
open S02.Prop01Labels S02.Prop01Balance

/-- Joint continuity of the inverse follows from the order of the label map. -/
private theorem continuousOn_inverseLabels {label inverse : ℝ → ℝ → ℝ} {a T : ℝ}
    (hmono : ∀ t ∈ Ioo a T, StrictMono (fun z => label z t))
    (htime : ∀ z t, t ∈ Ioo a T → ContinuousAt (label z) t)
    (hinverse : ∀ s t, t ∈ Ioo a T → label (inverse s t) t = s) :
    ContinuousOn (fun p : ℝ × ℝ => inverse p.2 p.1) (Ioo a T ×ˢ univ) := by
  intro p hp
  apply ContinuousAt.continuousWithinAt
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let z := inverse p.2 p.1
  have hlo : label (z - ε) p.1 < p.2 := by
    rw [← hinverse p.2 p.1 hp.1]
    exact hmono p.1 hp.1 (sub_lt_self _ hε)
  have hhi : p.2 < label (z + ε) p.1 := by
    rw [← hinverse p.2 p.1 hp.1]
    exact hmono p.1 hp.1 (lt_add_of_pos_right _ hε)
  have hclo : ContinuousAt (fun q : ℝ × ℝ => label (z - ε) q.1) p :=
    (htime (z - ε) p.1 hp.1).comp continuousAt_fst
  have hchi : ContinuousAt (fun q : ℝ × ℝ => label (z + ε) q.1) p :=
    (htime (z + ε) p.1 hp.1).comp continuousAt_fst
  filter_upwards [hclo.eventually_lt continuousAt_snd hlo,
    continuousAt_snd.eventually_lt hchi hhi,
    (isOpen_Ioo.prod isOpen_univ).mem_nhds hp] with q hL hR hq
  have hvalue : label (inverse q.2 q.1) q.1 = q.2 := hinverse q.2 q.1 hq.1
  have hL' : z - ε < inverse q.2 q.1 :=
    (hmono q.1 hq.1).lt_iff_lt.mp (hL.trans_le hvalue.ge)
  have hR' : inverse q.2 q.1 < z + ε :=
    (hmono q.1 hq.1).lt_iff_lt.mp (hvalue.trans_lt hR)
  change dist (inverse q.2 q.1) z < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Section normalization determines the joint flux on every interior time window. -/
private theorem continuousOn_flux_Ioo {Q Qz : ℝ → ℝ → ℝ} {L a T : ℝ}
    (hL : 0 < L)
    (hQz : ContinuousOn (fun p : ℝ × ℝ => Qz p.1 p.2) (univ ×ˢ Ioo a T))
    (hd : ∀ z t, t ∈ Ioo a T → HasDerivAt (fun x => Q x t) (Qz z t) z)
    (hmean : ∀ t ∈ Ioo a T, (∫ z in 0..L, Q z t) = 0) :
    ContinuousOn (fun p : ℝ × ℝ => Q p.1 p.2) (univ ×ˢ Ioo a T) := by
  intro p hp
  obtain ⟨c, hac, hct⟩ := exists_between hp.2.1
  obtain ⟨d, htd, hdT⟩ := exists_between hp.2.2
  have hsub : Icc c d ⊆ Ioo a T := Icc_subset_Ioo hac hdT
  have hlocal := continuousOn_sectionFlux_from_normalization hL (hct.le.trans htd.le)
    (hQz.mono (prod_mono_right hsub)) (fun z t ht => hd z t (hsub ht))
    (fun t ht => hmean t (hsub ht))
  have hnear : (univ : Set ℝ) ×ˢ Icc c d ∈ 𝓝 p :=
    prod_mem_nhds univ_mem (Icc_mem_nhds hct htd)
  exact ((hlocal p ⟨mem_univ _, hct.le, htd.le⟩).continuousAt hnear).continuousWithinAt

/-- A positive classical Stokes graph supplies the exact late-time volume evolution. -/
theorem exists_volumeEvolution {L η γ a T z₀ t₀ : ℝ} [Fact (0 < L)]
    (hη : 0 < η) (hγ : 0 < γ) (ht₀ : t₀ ∈ Ioo a T)
    {h : ℝ → AddCircle L → ℝ} {u : ℝ → Velocity L} {p : ℝ → Pressure L}
    (hpos : ∀ t ∈ Ioo a T, ∀ z, 0 < h t z)
    (hspace : ∀ t ∈ Ioo a T, ContDiff ℝ 5 (liftCircle L (h t)))
    (hjoint : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => liftCircle L (h q.2) q.1)
      (univ ×ˢ Ioo a T))
    (hStokes : ∀ t ∈ Ioo a T, ClassicalStokes η γ (h t) (u t) (p t))
    (hkin : KinematicOn (Ioo a T) h u) :
    let g := fun z t => liftCircle L (h t) z
    let S := labelPeriod g L t₀
    ∃ (label inverse : ℝ → ℝ → ℝ) (F : VolumeEvolution S L a T),
      0 < S ∧
      label = volumeLabel g (S02.Prop01.flux h u) z₀ t₀ ∧
      S02.Prop01.VolumeLabelReduction η γ (Ioo a T) t₀ h u p label inverse ∧
      F.h = (fun t z => g z t) ∧ F.Q = (fun t z => S02.Prop01.flux h u z t) ∧
      F.Z = (fun t s => inverse s t) ∧
      F.Ht = (fun t s => fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2)
        (inverse s t, t) (F.V t s, 1)) := by
  let g (z t : ℝ) := liftCircle L (h t) z
  let S := labelPeriod g L t₀
  let Q := S02.Prop01.flux h u
  let Dg := fderiv ℝ (fun q : ℝ × ℝ => g q.1 q.2)
  let Qz (z t : ℝ) := -(2 * Real.pi * g z t * Dg (z, t) (0, 1))
  have hL : 0 < L := Fact.out
  have hopen : IsOpen ((univ : Set ℝ) ×ˢ Ioo a T) := isOpen_univ.prod isOpen_Ioo
  have hD (q : ℝ × ℝ) (hq : q ∈ (univ : Set ℝ) ×ˢ Ioo a T) :
      HasFDerivAt (fun q : ℝ × ℝ => g q.1 q.2) (Dg q) q :=
    ((hjoint.contDiffAt (hopen.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
  have hDC : ContinuousOn Dg (univ ×ˢ Ioo a T) :=
    hjoint.continuousOn_fderiv_of_isOpen hopen (by simp)
  have hkin' (z t : ℝ) (ht : t ∈ Ioo a T) :
      Dg (z, t) (0, 1) = kinematicVelocity (h t) (u t) z := by
    have hd : HasDerivAt (g z) (Dg (z, t) (0, 1)) t :=
      (hD (z, t) ⟨mem_univ _, ht⟩).comp_hasDerivAt_of_eq t
        ((hasDerivAt_const t z).prodMk (hasDerivAt_id t)) rfl
    exact hd.unique ((hkin t ht z).hasDerivAt (isOpen_Ioo.mem_nhds ht))
  have hc₂ (t : ℝ) (ht : t ∈ Ioo a T) : ContDiff ℝ 2 (liftCircle L (h t)) :=
    (hspace t ht).of_le (by norm_num)
  have hc (t : ℝ) (ht : t ∈ Ioo a T) : Continuous (h t) :=
    isQuotientMap_quotient_mk'.continuous_iff.mpr (hspace t ht).continuous
  have hgp (z t : ℝ) (ht : t ∈ Ioo a T) : 0 < g z t := hpos t ht (z : AddCircle L)
  have hS : 0 < S := labelPeriod_pos hL (hspace t₀ ht₀).continuous (fun z => hgp z t₀ ht₀)
  obtain ⟨label, inverse, hlabel, hred⟩ := S02.Prop01.result hη hγ
    ordConnected_Ioo (z₀ := z₀) ht₀ hpos hc₂
    (fun q hq => (hD q hq).hasFDerivWithinAt) hDC hStokes hkin'
  let Z (t s : ℝ) := inverse s t
  let H (t s : ℝ) := g (Z t s) t
  let V (t s : ℝ) := Q (Z t s) t / (Real.pi * H t s ^ 2)
  let Ht (t s : ℝ) := Dg (Z t s, t) (V t s, 1)
  have hmono (t : ℝ) (ht : t ∈ Ioo a T) : StrictMono (fun z => label z t) := by
    rw [hlabel]
    exact volumeLabel_strictMono (hspace t ht).continuous (fun z => hgp z t ht)
  have hZC : ContinuousOn (fun p : ℝ × ℝ => Z p.1 p.2) (Ioo a T ×ˢ univ) :=
    continuousOn_inverseLabels hmono
      (fun z t ht => ((hred.labelTime z t ht).hasDerivAt (isOpen_Ioo.mem_nhds ht)).continuousAt)
      hred.inverseRight
  have hPC : ContinuousOn (fun p : ℝ × ℝ => (Z p.1 p.2, p.1)) (Ioo a T ×ˢ univ) :=
    hZC.prodMk continuous_fst.continuousOn
  have hPM : MapsTo (fun p : ℝ × ℝ => (Z p.1 p.2, p.1)) (Ioo a T ×ˢ univ)
      (univ ×ˢ Ioo a T) := fun _ hp => ⟨mem_univ _, hp.1⟩
  have hHC : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Ioo a T ×ˢ univ) :=
    hjoint.continuousOn.comp hPC hPM
  have hHd (t s : ℝ) (ht : t ∈ Ioo a T) : 0 < H t s := hgp _ t ht
  have hQd (z t : ℝ) (ht : t ∈ Ioo a T) : HasDerivAt (fun x => Q x t) (Qz z t) z :=
    (hasDerivAt_sectionFlux (hc t ht) (hpos t ht) ((hc₂ t ht).of_le (by norm_num))
      (hStokes t ht) z).congr_deriv (by simp only [Qz, g, hkin' z t ht])
  have hQmean (t : ℝ) (ht : t ∈ Ioo a T) : (∫ z in 0..L, Q z t) = 0 :=
    sectionFlux_integral_eq_zero (hc t ht) (hStokes t ht)
  have hQzC : ContinuousOn (fun p : ℝ × ℝ => Qz p.1 p.2) (univ ×ˢ Ioo a T) :=
    ((continuousOn_const.mul hjoint.continuousOn).mul
      (hDC.clm_apply continuousOn_const)).neg
  have hQC := continuousOn_flux_Ioo hL hQzC hQd hQmean
  have hVC : ContinuousOn (fun p : ℝ × ℝ => V p.1 p.2) (Ioo a T ×ˢ univ) :=
    (hQC.comp hPC hPM).div (continuousOn_const.mul (hHC.pow 2)) fun p hp =>
      mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 (hHd p.1 p.2 hp.1).ne')
  have hHtC : ContinuousOn (fun p : ℝ × ℝ => Ht p.1 p.2) (Ioo a T ×ˢ univ) :=
    (hDC.comp hPC hPM).clm_apply (hVC.prodMk continuousOn_const)
  have hZtime (t : ℝ) (ht : t ∈ Ioo a T) (s : ℝ) : HasDerivAt (fun v => Z v s) (V t s) t :=
    (hred.inverseTime s t ht).hasDerivAt (isOpen_Ioo.mem_nhds ht)
  have hZshift (t : ℝ) (ht : t ∈ Ioo a T) (s : ℝ) : Z t (s + S) = Z t s + L := by
    have hs : label (Z t s + L) t = s + S :=
      (hred.labelShift (Z t s) t ht).trans (congrArg (fun x => x + S) (hred.inverseRight s t ht))
    change inverse (s + S) t = inverse s t + L
    rw [← hs]
    exact hred.inverseLeft (Z t s + L) t ht
  have hHp (t : ℝ) (ht : t ∈ Ioo a T) : Function.Periodic (H t) S := by
    intro s
    change g (Z t (s + S)) t = g (Z t s) t
    rw [hZshift t ht s]
    exact liftCircle_periodic (h t) (Z t s)
  have hQp (t : ℝ) : Function.Periodic (fun z => Q z t) L := sectionFlux_periodic (u t)
  let F : VolumeEvolution S L a T := {
    H := H
    Ht := Ht
    Z := Z
    V := V
    h := fun t z => g z t
    Q := fun t z => Q z t
    jets := fun t j s => H t s ^ (j - 1) * iteratedDeriv j (fun z => g z t) (Z t s)
    H_joint := hHC
    Ht_joint := hHtC
    Z_joint := hZC
    V_joint := hVC
    H_pos := fun t ht s => hHd t s ht
    H_time := fun t ht s =>
      (hD (Z t s, t) ⟨mem_univ _, ht⟩).comp_hasDerivAt_of_eq t
        ((hZtime t ht s).prodMk (hasDerivAt_id t)) rfl
    Z_space := fun t ht s => hred.inverseAxial s t ht
    Z_time := hZtime
    Z_shift := hZshift
    H_period := hHp
    V_period := fun t ht s => by
      change Q (Z t (s + S)) t / (Real.pi * H t (s + S) ^ 2) =
        Q (Z t s) t / (Real.pi * H t s ^ 2)
      rw [hZshift t ht s, hHp t ht s]
      exact congrArg (fun q : ℝ => q / (Real.pi * H t s ^ 2)) (hQp t (Z t s))
    Q_cont := fun t ht =>
      continuous_iff_continuousAt.mpr (fun z => (hQd z t ht).continuousAt)
    Q_period := fun t _ => hQp t
    Q_mean := hQmean
    graph := fun _ _ _ => rfl
    V_eq := fun _ _ _ => rfl
    jet_id := fun _ _ _ _ _ _ => rfl
    jet_exists := fun t ht z j hj =>
      (hspace t ht).differentiable_iteratedDeriv j (by exact_mod_cast hj) z }
  exact ⟨label, inverse, F, hS, hlabel, hred, rfl, rfl, rfl, rfl⟩

end DropFormation.Manuscript.AppG.Prop01StokesState
