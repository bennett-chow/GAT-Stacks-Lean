/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.VectorBundle.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform disks in open vector-bundle neighborhoods

A continuous positive absolutely homogeneous gauge on a finite-dimensional real
vector bundle has a uniform positive disk radius over a neighborhood of any
compact base set. The radius is obtained by a finite cover, with no continuous
choice of radii and no metric or norm assigned to the fibers. Empty compact sets
and zero-dimensional fibers are allowed.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter Bundle
open scoped Topology
namespace Bundle
variable {B F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- A continuous positive homogeneous gauge has a locally uniform coercivity
constant on a finite-dimensional fiber. The parameter space needs no metric. -/
private theorem local_coercivity_of_positive_homogeneous
    {S : Set B} (hS : IsOpen S) (N : B × F → ℝ)
    (hN : ContinuousOn N (S ×ˢ univ))
    (hhom : ∀ b ∈ S, ∀ r : ℝ, ∀ v : F, N (b, r • v) = |r| * N (b, v))
    {b₀ : B} (hb₀ : b₀ ∈ S) (hpos : ∀ v : F, v ≠ 0 → 0 < N (b₀, v)) :
    ∃ V : Set B, IsOpen V ∧ b₀ ∈ V ∧ V ⊆ S ∧ ∃ c : ℝ, 0 < c ∧
      ∀ b ∈ V, ∀ v : F, c * ‖v‖ ≤ N (b, v) := by
  have hsphere : IsCompact (Metric.sphere (0 : F) 1) := isCompact_sphere _ _
  have hN₀ : ContinuousOn (fun v : F => N (b₀, v)) (Metric.sphere (0 : F) 1) :=
    hN.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ _ => ⟨hb₀, mem_univ _⟩)
  obtain ⟨c, hc, hclower⟩ := hsphere.exists_forall_le' hN₀ (by
    intro v hv
    apply hpos v
    intro hv0
    simp [hv0] at hv)
  let O : Set (B × F) := (S ×ˢ univ) ∩ N ⁻¹' Ioi (c / 2)
  have hO : IsOpen O := hN.isOpen_inter_preimage (hS.prod isOpen_univ) isOpen_Ioi
  have hSO : ({b₀} : Set B) ×ˢ Metric.sphere (0 : F) 1 ⊆ O := by
    rintro ⟨b, v⟩ ⟨rfl, hv⟩
    exact ⟨⟨hb₀, mem_univ _⟩, lt_of_lt_of_le (by linarith) (hclower v hv)⟩
  obtain ⟨A, D, hA, _, hbA, hsD, hAD⟩ := generalized_tube_lemma isCompact_singleton hsphere hO hSO
  refine ⟨A ∩ S, hA.inter hS, ⟨hbA (mem_singleton _), hb₀⟩, inter_subset_right,
    c / 2, by positivity, ?_⟩
  intro b hb v
  by_cases hv : v = 0
  · subst v
    have hzero := hhom b hb.2 0 0
    simp only [zero_smul, abs_zero, zero_mul] at hzero
    simp [hzero]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu : ‖v‖⁻¹ • v ∈ Metric.sphere (0 : F) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv,
        Real.norm_eq_abs, abs_of_pos hvpos, inv_mul_cancel₀ hvpos.ne']
    have hlow := (hAD (show (b, ‖v‖⁻¹ • v) ∈ A ×ˢ D from ⟨hb.1, hsD hu⟩)).2
    change c / 2 < N (b, ‖v‖⁻¹ • v) at hlow
    rw [hhom b hb.2, abs_of_pos (inv_pos.mpr hvpos), inv_mul_eq_div] at hlow
    exact (lt_div_iff₀ hvpos).mp hlow |>.le

end Bundle

namespace Bundle
variable {B F : Type*} [TopologicalSpace B]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommMonoid (E b)] [∀ b, Module ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]
open Bundle

private theorem local_gauge_disk_subset
    {S : Set B} (hS : IsOpen S) (ρ : TotalSpace F E → ℝ)
    (hρ : ContinuousOn ρ (TotalSpace.proj ⁻¹' S))
    (hhom : ∀ b ∈ S, ∀ r : ℝ, ∀ v : E b, ρ ⟨b, r • v⟩ = |r| * ρ ⟨b, v⟩)
    (hpos : ∀ b ∈ S, ∀ v : E b, v ≠ 0 → 0 < ρ ⟨b, v⟩)
    {U : Set (TotalSpace F E)} (hU : IsOpen U) {b : B} (hbS : b ∈ S)
    (hbU : zeroSection F E b ∈ U) :
    ∃ V : Set B, IsOpen V ∧ b ∈ V ∧ V ⊆ S ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q : TotalSpace F E, q.proj ∈ V → ρ q < r → q ∈ U := by
  let e := trivializationAt F E b
  have hb : b ∈ e.baseSet := mem_baseSet_trivializationAt F E b
  let N : B × F → ℝ := fun p => ρ (e.toOpenPartialHomeomorph.symm p)
  have hN : ContinuousOn N ((e.baseSet ∩ S) ×ˢ univ) := by
    apply hρ.comp (e.toOpenPartialHomeomorph.symm.continuousOn.mono ?_) ?_
    · intro p hp
      exact e.mem_target.mpr hp.1.1
    · intro p hp
      change (e.toOpenPartialHomeomorph.symm p).proj ∈ S
      rw [e.proj_symm_apply (e.mem_target.mpr hp.1.1)]
      exact hp.1.2
  have hNh : ∀ p ∈ e.baseSet ∩ S, ∀ r : ℝ, ∀ v : F,
      N (p, r • v) = |r| * N (p, v) := by
    intro p hp r v
    dsimp only [N]
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) p hp.1,
      e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) p hp.1, map_smul]
    exact hhom p hp.2 r _
  have hNp : ∀ v : F, v ≠ 0 → 0 < N (b, v) := by
    intro v hv
    dsimp only [N]
    rw [e.symm_apply_eq_mk_continuousLinearEquivAt_symm (R := ℝ) b hb]
    apply hpos b hbS
    intro hz
    apply hv
    apply (e.continuousLinearEquivAt ℝ b hb).symm.injective
    rw [map_zero]
    exact hz
  obtain ⟨A, hA, hbA, hAS, c, hc, hbound⟩ :=
    local_coercivity_of_positive_homogeneous (e.open_baseSet.inter hS) N hN hNh ⟨hb, hbS⟩ hNp
  have hz : e.toOpenPartialHomeomorph.symm (b, (0 : F)) = zeroSection F E b := by
    rw [← e.zeroSection ℝ hb]
    exact e.left_inv (e.mem_source.mpr hb)
  have hp : e.toOpenPartialHomeomorph.symm ⁻¹' U ∈ 𝓝 (b, (0 : F)) :=
    (e.toOpenPartialHomeomorph.symm.continuousAt (e.mem_target.mpr hb)).preimage_mem_nhds
      (hz.symm ▸ hU.mem_nhds hbU)
  obtain ⟨W, hW, D, hD, hWD⟩ := mem_nhds_prod_iff.mp hp
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hD
  obtain ⟨V, hVsub, hV, hbV⟩ := mem_nhds_iff.mp (inter_mem (hA.mem_nhds hbA) hW)
  refine ⟨V, hV, hbV, fun p hp => (hAS (hVsub hp).1).2, c * δ, mul_pos hc hδ, ?_⟩
  intro q hq hρq
  have hqA := (hVsub hq).1
  have hqb := (hAS hqA).1
  have hnorm : c * ‖(e q).2‖ ≤ ρ q := by
    have h := hbound q.proj hqA (e q).2
    change c * ‖(e q).2‖ ≤ ρ (e.toOpenPartialHomeomorph.symm (q.proj, (e q).2)) at h
    rwa [e.symm_apply_mk_proj (e.mem_source.mpr hqb)] at h
  have hcoord : ‖(e q).2‖ < δ := by nlinarith
  have hpair : e q ∈ W ×ˢ D := by
    refine ⟨?_, hball ?_⟩
    · simpa only [e.coe_fst (e.mem_source.mpr hqb)] using (hVsub hq).2
    · simpa only [Metric.mem_ball, dist_zero_right] using hcoord
  have hqU := hWD hpair
  change e.toOpenPartialHomeomorph.symm (e.toOpenPartialHomeomorph q) ∈ U at hqU
  rwa [e.toOpenPartialHomeomorph.left_inv (e.mem_source.mpr hqb)] at hqU

/-- Uniform disk containment for an actual continuous positive homogeneous gauge
on a finite-dimensional vector bundle, including an open base collar. -/
theorem exists_uniform_gauge_disk_subset
    {S : Set B} (hS : IsOpen S) (ρ : TotalSpace F E → ℝ)
    (hρ : ContinuousOn ρ (TotalSpace.proj ⁻¹' S))
    (hhom : ∀ b ∈ S, ∀ r : ℝ, ∀ v : E b, ρ ⟨b, r • v⟩ = |r| * ρ ⟨b, v⟩)
    (hpos : ∀ b ∈ S, ∀ v : E b, v ≠ 0 → 0 < ρ ⟨b, v⟩)
    {C : Set B} (hC : IsCompact C) (hCS : C ⊆ S)
    {U : Set (TotalSpace F E)} (hU : IsOpen U)
    (hCU : ∀ b ∈ C, zeroSection F E b ∈ U) :
    ∃ V : Set B, IsOpen V ∧ C ⊆ V ∧ V ⊆ S ∧ ∃ r : ℝ, 0 < r ∧
      ∀ q : TotalSpace F E, q.proj ∈ V → ρ q < r → q ∈ U := by
  classical
  choose V hV hbV hVS r hr hsub using
    (fun b : C => local_gauge_disk_subset hS ρ hρ hhom hpos hU (hCS b.2) (hCU b.1 b.2))
  obtain ⟨s, hs⟩ := hC.elim_finite_subcover V hV (by
    intro b hb
    exact mem_iUnion.mpr ⟨⟨b, hb⟩, hbV ⟨b, hb⟩⟩)
  obtain ⟨δ, hδ, hδr⟩ := (s.finite_toSet.image r).isCompact.exists_forall_le'
    continuousOn_id (by
      rintro a ⟨b, _, rfl⟩
      exact hr b)
  refine ⟨⋃ b ∈ s, V b, isOpen_biUnion (fun b _ => hV b), hs, ?_, δ, hδ, ?_⟩
  · intro q hq
    obtain ⟨b, _, hbq⟩ := mem_iUnion₂.mp hq
    exact hVS b hbq
  · intro q hq hnorm
    obtain ⟨b, hbs, hbq⟩ := mem_iUnion₂.mp hq
    exact hsub b q hbq (hnorm.trans_le (hδr (r b) ⟨b, hbs, rfl⟩))

end Bundle
