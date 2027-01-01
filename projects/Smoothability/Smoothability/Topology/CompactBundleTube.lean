/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import TauCeti.Topology.VectorBundle.Riemannian
public import Mathlib.Topology.Order.Compact

/-! # Uniform small disk bundles over a compact base -/

public section
open Bundle Set
open scoped Topology
noncomputable section
namespace Smoothability

private theorem exists_pos_sublevel_subset {X : Type*} [TopologicalSpace X]
    {g : X → ℝ} (hg : Continuous g) (hc : IsCompact {x | g x ≤ 1})
    {U : Set X} (hU : IsOpen U) (hzero : {x | g x ≤ 0} ⊆ U) :
    ∃ r > 0, {x | g x < r} ⊆ U := by
  let K := {x | g x ≤ 1} ∩ Uᶜ
  have hK : IsCompact K := hc.inter_right hU.isClosed_compl
  rcases K.eq_empty_or_nonempty with he | hne
  · refine ⟨1, zero_lt_one, fun x hx => ?_⟩
    by_contra hxU
    have hxK : x ∈ K := ⟨le_of_lt (show g x < 1 from hx), hxU⟩
    simp only [he, mem_empty_iff_false] at hxK
  · obtain ⟨x, hx, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
    have hxpos : 0 < g x := lt_of_not_ge fun h => hx.2 (hzero h)
    refine ⟨min 1 (g x), lt_min zero_lt_one hxpos, fun y hy => ?_⟩
    by_contra hyU
    have hy' : g y < min 1 (g x) := hy
    have hyK : y ∈ K := ⟨(hy'.trans_le (min_le_left _ _)).le, hyU⟩
    exact not_lt_of_ge (hmin hyK) (hy'.trans_le (min_le_right _ _))

variable {B : Type*} [TopologicalSpace B] [T2Space B] [CompactSpace B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  (E : B → Type*) [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [FiberBundle F E] [VectorBundle ℝ F E]
  [IsContinuousRiemannianBundle F E]

/-- Every open neighborhood of the zero section in a finite-dimensional continuous Riemannian
bundle over a compact Hausdorff base contains a uniform positive-radius open disk bundle. -/
theorem exists_pos_norm_lt_subset_zeroSection {U : Set (TotalSpace F E)} (hU : IsOpen U)
    (hzero : ∀ x, zeroSection F E x ∈ U) :
    ∃ r > 0, {p : TotalSpace F E | ‖p.2‖ < r} ⊆ U := by
  have hc : IsCompact {p : TotalSpace F E | ‖p.2‖ ≤ 1} := by
    simpa only [mem_univ, true_and] using (isCompact_univ : IsCompact (univ : Set B)).norm_le_bundle
      (F := F) (E := E) 1
  apply exists_pos_sublevel_subset (TauCeti.continuous_norm_bundle F E) hc hU
  intro p hp
  have hz : p.2 = 0 := norm_eq_zero.mp (le_antisymm hp (norm_nonneg _))
  have heq : p = zeroSection F E p.proj := by
    exact (TotalSpace.eta p).symm.trans (congrArg (TotalSpace.mk p.proj) hz)
  exact heq.symm ▸ hzero p.proj

/-- A map retaining the base coordinate and locally injective near every zero vector is
injective on a uniform positive-radius open disk bundle over a compact Hausdorff base. -/
theorem exists_pos_injOn_norm_lt_of_zeroSection {Y : Type*} (f : TotalSpace F E → Y)
    (bmap : Y → B) (hbase : ∀ p, bmap (f p) = p.proj)
    (hlocal : ∀ x, ∃ U : Set (TotalSpace F E), IsOpen U ∧ zeroSection F E x ∈ U ∧
      InjOn f U) :
    ∃ r > 0, InjOn f {p : TotalSpace F E | ‖p.2‖ < r} := by
  choose U hU hzero hinj using hlocal
  let V : Set (TotalSpace F E × TotalSpace F E) :=
    (⋃ x, U x ×ˢ U x) ∪ {p | p.1.proj ≠ p.2.proj}
  have hV : IsOpen V := (isOpen_iUnion fun x => (hU x).prod (hU x)).union
    (isClosed_eq ((FiberBundle.continuous_proj F E).comp continuous_fst)
      ((FiberBundle.continuous_proj F E).comp continuous_snd)).isOpen_compl
  let g : TotalSpace F E × TotalSpace F E → ℝ := fun p => max ‖p.1.2‖ ‖p.2.2‖
  have hg : Continuous g := ((TauCeti.continuous_norm_bundle F E).comp continuous_fst).max
    ((TauCeti.continuous_norm_bundle F E).comp continuous_snd)
  have hc : IsCompact {p : TotalSpace F E | ‖p.2‖ ≤ 1} := by
    simpa only [mem_univ, true_and] using (isCompact_univ : IsCompact (univ : Set B)).norm_le_bundle
      (F := F) (E := E) 1
  have hcg : IsCompact {p | g p ≤ 1} := by
    convert hc.prod hc using 1
    ext p
    change max ‖p.1.2‖ ‖p.2.2‖ ≤ 1 ↔ ‖p.1.2‖ ≤ 1 ∧ ‖p.2.2‖ ≤ 1
    exact max_le_iff
  have hzeroV : {p | g p ≤ 0} ⊆ V := by
    intro p hp
    change max ‖p.1.2‖ ‖p.2.2‖ ≤ 0 at hp
    by_cases hbasep : p.1.proj = p.2.proj
    · left
      apply mem_iUnion.mpr
      refine ⟨p.1.proj, ?_, ?_⟩
      · have hnorm := (max_le_iff.mp hp).1
        have hz : p.1.2 = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
        have heq : p.1 = zeroSection F E p.1.proj :=
          (TotalSpace.eta p.1).symm.trans (congrArg (TotalSpace.mk p.1.proj) hz)
        exact heq.symm ▸ hzero p.1.proj
      · have hnorm := (max_le_iff.mp hp).2
        have hz : p.2.2 = 0 := norm_eq_zero.mp (le_antisymm hnorm (norm_nonneg _))
        have heq : p.2 = zeroSection F E p.1.proj :=
          ((TotalSpace.eta p.2).symm.trans (congrArg (TotalSpace.mk p.2.proj) hz)).trans
            (congrArg (zeroSection F E) hbasep.symm)
        exact heq.symm ▸ hzero p.1.proj
    · exact Or.inr hbasep
  obtain ⟨r, hr, hsub⟩ := exists_pos_sublevel_subset hg hcg hV hzeroV
  refine ⟨r, hr, fun p hp q hq hpq => ?_⟩
  have hpqbase : p.proj = q.proj := (hbase p).symm.trans ((congrArg bmap hpq).trans (hbase q))
  have hgood := hsub (show g (p, q) < r from max_lt hp hq)
  rcases hgood with hgood | hbad
  · obtain ⟨x, hx⟩ := mem_iUnion.mp hgood
    exact hinj x hx.1 hx.2 hpq
  · exact (hbad hpqbase).elim

end Smoothability
