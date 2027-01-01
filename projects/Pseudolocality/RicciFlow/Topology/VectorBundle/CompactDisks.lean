/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Topology.Compactness.LocallyCompact
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Compact local disks in a continuous Riemannian vector bundle -/
set_option autoImplicit false
noncomputable section
open Set Bundle Filter
open scoped Topology
namespace RicciFlow.Topology.VectorBundle
variable {B F : Type*} [TopologicalSpace B] [T2Space B] [LocallyCompactSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [FiberBundle F E] [VectorBundle ℝ F E] [IsContinuousRiemannianBundle F E]

/-- A compact base neighborhood controls the entire bounded disk in each fiber.
This is local in the base and requires no global trivialization. -/
theorem exists_compact_local_disk (x : B) (R : ℝ) :
    ∃ V : Set B, V ∈ nhds x ∧ IsCompact {u : TotalSpace F E | u.proj ∈ V ∧ ‖u.snd‖ ≤ R} := by
  let e := trivializationAt F E x
  obtain ⟨C, hC, hbound⟩ := eventually_norm_trivializationAt_lt F E x
  have hbase : e.baseSet ∈ nhds x :=
    e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x)
  obtain ⟨V, hVnhds, hVsub, hVc⟩ :=
    LocallyCompactSpace.local_compact_nhds x _ (inter_mem hbase hbound)
  have hVbase : V ⊆ e.baseSet := fun y hy => (hVsub hy).1
  let P := V ×ˢ Metric.closedBall (0 : F) (C * max R 0)
  have hP : IsCompact P := hVc.prod (isCompact_closedBall _ _)
  have hPt : P ⊆ e.target := fun z hz => e.mem_target.mpr (hVbase hz.1)
  have hImage : IsCompact (e.toOpenPartialHomeomorph.symm '' P) :=
    hP.image_of_continuousOn (e.toOpenPartialHomeomorph.continuousOn_symm.mono hPt)
  have hn : Continuous (fun u : TotalSpace F E => ‖u.snd‖) := by
    have hi : Continuous (fun u : TotalSpace F E => inner ℝ u.snd u.snd) :=
      continuous_id.inner_bundle continuous_id
    simpa only [real_inner_self_eq_norm_sq, Real.sqrt_sq_eq_abs, abs_norm] using hi.sqrt
  have hclosed : IsClosed {u : TotalSpace F E | u.proj ∈ V ∧ ‖u.snd‖ ≤ R} :=
    (hVc.isClosed.preimage (FiberBundle.continuous_proj F E)).inter
      (isClosed_le hn continuous_const)
  refine ⟨V, hVnhds, hImage.of_isClosed_subset hclosed ?_⟩
  intro u hu
  have hus : u ∈ e.source := e.mem_source.mpr (hVbase hu.1)
  refine ⟨e u, ⟨?_, ?_⟩, e.toOpenPartialHomeomorph.left_inv hus⟩
  · simpa only [e.coe_fst hus] using hu.1
  · rw [Metric.mem_closedBall, dist_zero_right]
    have he : (e.continuousLinearMapAt ℝ u.proj) u.snd = (e u).2 :=
      Bundle.Trivialization.continuousLinearMapAt_apply_of_mem
        (R := ℝ) (e := e) (hVbase hu.1) u.snd
    rw [← he]
    calc
      _ ≤ ‖e.continuousLinearMapAt ℝ u.proj‖ * ‖u.snd‖ :=
        (e.continuousLinearMapAt ℝ u.proj).le_opNorm u.snd
      _ ≤ C * ‖u.snd‖ :=
        mul_le_mul_of_nonneg_right (hVsub hu.1).2.le (norm_nonneg _)
      _ ≤ C * max R 0 := mul_le_mul_of_nonneg_left (hu.2.trans (le_max_left _ _)) hC.le

end RicciFlow.Topology.VectorBundle
