import DropFormation.Manuscript.AppG.Prop01Assembly

/-!
# Restriction to a late positive-time interval
-/

namespace DropFormation.Manuscript.AppG.Prop01Assembly.VolumeEvolution

open Set

/-- The volume evolution keeps the same lifts and heights on a later interval. -/
def restrictLeft {S L a b T : ℝ} (F : VolumeEvolution S L a T) (hab : a ≤ b) : VolumeEvolution S L b T where
  H := F.H
  Ht := F.Ht
  Z := F.Z
  V := F.V
  h := F.h
  Q := F.Q
  jets := F.jets
  H_joint := F.H_joint.mono (prod_mono_left (Ioo_subset_Ioo_left hab))
  Ht_joint := F.Ht_joint.mono (prod_mono_left (Ioo_subset_Ioo_left hab))
  Z_joint := F.Z_joint.mono (prod_mono_left (Ioo_subset_Ioo_left hab))
  V_joint := F.V_joint.mono (prod_mono_left (Ioo_subset_Ioo_left hab))
  H_pos := fun t ht => F.H_pos t (Ioo_subset_Ioo_left hab ht)
  H_time := fun t ht => F.H_time t (Ioo_subset_Ioo_left hab ht)
  Z_space := fun t ht => F.Z_space t (Ioo_subset_Ioo_left hab ht)
  Z_time := fun t ht => F.Z_time t (Ioo_subset_Ioo_left hab ht)
  Z_shift := fun t ht => F.Z_shift t (Ioo_subset_Ioo_left hab ht)
  H_period := fun t ht => F.H_period t (Ioo_subset_Ioo_left hab ht)
  V_period := fun t ht => F.V_period t (Ioo_subset_Ioo_left hab ht)
  Q_cont := fun t ht => F.Q_cont t (Ioo_subset_Ioo_left hab ht)
  Q_period := fun t ht => F.Q_period t (Ioo_subset_Ioo_left hab ht)
  Q_mean := fun t ht => F.Q_mean t (Ioo_subset_Ioo_left hab ht)
  graph := fun t ht => F.graph t (Ioo_subset_Ioo_left hab ht)
  V_eq := fun t ht => F.V_eq t (Ioo_subset_Ioo_left hab ht)
  jet_id := fun t ht => F.jet_id t (Ioo_subset_Ioo_left hab ht)
  jet_exists := fun t ht => F.jet_exists t (Ioo_subset_Ioo_left hab ht)

end DropFormation.Manuscript.AppG.Prop01Assembly.VolumeEvolution
