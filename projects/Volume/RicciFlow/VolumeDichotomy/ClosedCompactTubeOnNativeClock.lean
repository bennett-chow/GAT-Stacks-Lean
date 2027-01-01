/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Spacetime.FlowBox

/-! # Uniform short clock transport of a compact subset of a physical slice -/
noncomputable section
open Set Filter RicciFlow.Geometry
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- A compact subset of a single slice has a compact two-sided clock tube inside
each prescribed open neighborhood. The transported points use the original native
survival map and all start from the same physical slice. -/
theorem compact_native_clock_tube_inside_open {I : Set ℝ} {X : Type*} [TopologicalSpace X]
    (M : RicciFlowSpacetime I X) {t : ℝ} (ht : t ∈ interior I)
    (K : Set (M.slice t)) (compact : IsCompact K) (V : Set X) (op : IsOpen V)
    (inside : ∀ y ∈ K, (y : X) ∈ V) :
    ∃ ε > 0, ∃ C : Set X, IsCompact C ∧ C ⊆ V ∧
      ∀ y ∈ K, ∀ s : ℝ, |s - t| ≤ ε → s ∈ M.survivalTimes y ∧ M.survivalPoint y s ∈ C := by
  classical
  let U (φ : M.atlas) := ((Subtype.val : M.slice t → X) ⁻¹' range φ.val) ×ˢ interior φ.val.times
  let D := ⋃ φ, U φ
  have openD : IsOpen D := isOpen_iUnion fun φ =>
    (φ.val.isOpenEmbedding.isOpen_range.preimage continuous_subtype_val).prod isOpen_interior
  have survives (p : M.slice t × ℝ) (hp : p ∈ D) : p.2 ∈ M.survivalTimes p.1 := by
    obtain ⟨φ,hit⟩ := mem_iUnion.mp hp
    obtain ⟨⟨a,q⟩,eq⟩ := hit.1
    have move := RicciFlowSpacetime.survivesTo_chart_of_mem_times φ.property a q.2
      (interior_subset hit.2)
    rw [eq] at move
    exact move.mem_survivalTimes
  let Φ (p : M.slice t × ℝ) := M.survivalPoint p.1 p.2
  have cont : ContinuousOn Φ D := (M.continuousOn_survivalPoint_prod t).comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousOn
    (fun p hp => ⟨p.1.property,survives p hp⟩)
  have zero : K ×ˢ ({t} : Set ℝ) ⊆ D ∩ Φ ⁻¹' V := by
    rintro ⟨y,s⟩ ⟨hy,hs⟩
    have st : s = t := mem_singleton_iff.mp hs
    subst s
    have yt := M.mem_slice.mp y.property
    obtain ⟨φ,hφ,⟨⟨a,q⟩,hit⟩⟩ := M.exists_mem_range y.val
    have clock : (q : ℝ) = t := (φ.time_eq_of_apply_eq hit).symm.trans yt
    have nh : φ.times ∈ 𝓝 t := by
      have s := φ.times_mem_nhdsWithin (q : ℝ) q.2
      rw [clock,nhdsWithin_eq_nhds.mpr (mem_interior_iff_mem_nhds.mp ht)] at s
      exact s
    refine ⟨mem_iUnion.mpr ⟨⟨φ,hφ⟩,⟨⟨a,q⟩,hit⟩,mem_interior_iff_mem_nhds.mpr nh⟩,?_⟩
    change M.survivalPoint y.val t ∈ V
    have same := (congrArg (M.survivalPoint y.val) yt.symm).trans (M.survivalPoint_time y.val)
    exact (congrArg (fun z : X => z ∈ V) same).mpr (inside y hy)
  obtain ⟨A,B,_,openB,containsK,atT,product⟩ := generalized_tube_lemma compact
    isCompact_singleton (cont.isOpen_inter_preimage openD op) zero
  obtain ⟨δ,dp,ball⟩ := Metric.mem_nhds_iff.mp (openB.mem_nhds (atT (mem_singleton t)))
  let ε := δ/2
  let J := Icc (t-ε) (t+ε)
  have window {s : ℝ} (hs : s ∈ J) : |s-t| ≤ ε :=
    abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
  have valid : K ×ˢ J ⊆ D ∩ Φ ⁻¹' V := by
    intro p hp
    apply product
    refine ⟨containsK hp.1,ball ?_⟩
    rw [Metric.mem_ball,Real.dist_eq]
    exact (window hp.2).trans_lt (half_lt_self dp)
  refine ⟨ε,half_pos dp,Φ '' (K ×ˢ J),(compact.prod isCompact_Icc).image_of_continuousOn
    (cont.mono fun p hp => (valid hp).1),?_,?_⟩
  · rintro _ ⟨p,hp,rfl⟩
    exact (valid hp).2
  · intro y hy s hs
    have w := abs_le.mp hs
    have hp : (y,s) ∈ K ×ˢ J := ⟨hy,by linarith [w.1],by linarith [w.2]⟩
    exact ⟨survives _ (valid hp).1,⟨(y,s),hp,rfl⟩⟩

end RicciFlow.VolumeDichotomy
