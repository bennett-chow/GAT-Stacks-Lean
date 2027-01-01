/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.IntegralKernel.ManifoldSmoothing
import Mathlib.Geometry.Manifold.VectorBundle.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
/-! # Actual fiber integrals of smooth section families

A compact sample and fixed finite measure preserve joint smoothness, including
when the base point depends on parameters. Integration is the original Bochner
integral in each fiber. Local trivializations are used only in the proof.
Integrability is supplied separately by continuity of each fiber slice.
-/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace RicciFlow.Bundle
section Continuous
variable {P M N V : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace N] [CompactSpace N] [MeasurableSpace N] [BorelSpace N]
  [TopologicalSpace V] {W : M → Type*} [∀ x, NormedAddCommGroup (W x)]
  [TopologicalSpace (TotalSpace V W)] [FiberBundle V W]

/-- A continuous compact sample family is integrable in its actual fixed fiber. -/
theorem integrable_fiber_slice {U : Set P}
    (μ : Measure N) [IsFiniteMeasure μ] (b : P → M) (k : (p : P) → N → W (b p))
    (hk : ContinuousOn (fun q : P × N =>
      (⟨b q.1, k q.1 q.2⟩ : TotalSpace V W)) (U ×ˢ univ))
    {p : P} (hp : p ∈ U) : Integrable (k p) μ := by
  have hc : Continuous (fun y => (⟨b p, k p y⟩ : TotalSpace V W)) :=
    hk.comp_continuous (continuous_const.prodMk continuous_id)
      (fun y => ⟨hp, mem_univ y⟩)
  have hi : Continuous (k p) :=
    (FiberBundle.totalSpaceMk_isInducing V W (b p)).continuous_iff.mpr hc
  exact hi.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
end Continuous

section Smooth
variable {E H M F G N V EP HP P : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace N] [ChartedSpace G N] [IsManifold J ∞ N]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {W : M → Type*} [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
  [TopologicalSpace (TotalSpace V W)] [FiberBundle V W] [VectorBundle ℝ V W]
  [ContMDiffVectorBundle ∞ V W I]
  [CompactSpace N] [T2Space N] [SecondCountableTopology N]
  [MeasurableSpace N] [BorelSpace N]
  [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P]

/-- Actual fiber integration preserves smoothness over a smoothly varying base. -/
theorem contMDiffOn_integral_section_base {U : Set P} (hU : IsOpen U)
    (μ : Measure N) [IsFiniteMeasure μ] (b : P → M)
    (hb : ContMDiffOn IP I ∞ b U) (k : (p : P) → N → W (b p))
    (hk : ContMDiffOn (IP.prod J) (I.prod 𝓘(ℝ, V)) ∞
      (fun q : P × N => (⟨b q.1, k q.1 q.2⟩ : TotalSpace V W)) (U ×ˢ univ)) :
    ContMDiffOn IP (I.prod 𝓘(ℝ, V)) ∞
      (fun p => (⟨b p, ∫ y, k p y ∂μ⟩ : TotalSpace V W)) U := by
  intro p hp
  let e := trivializationAt V W (b p)
  have he : b p ∈ e.baseSet := mem_baseSet_trivializationAt V W (b p)
  apply ContMDiffAt.contMDiffWithinAt
  rw [e.contMDiffAt_iff (e.mem_source.mpr he)]
  refine ⟨hb.contMDiffAt (hU.mem_nhds hp), ?_⟩
  let U' := U ∩ b ⁻¹' e.baseSet
  have hU' : IsOpen U' := hb.continuousOn.isOpen_inter_preimage hU e.open_baseSet
  have hc : ContMDiffOn (IP.prod J) 𝓘(ℝ, V) ∞
      (fun q : P × N => (e ⟨b q.1, k q.1 q.2⟩).2)
      (U' ×ˢ univ) :=
    (e.contMDiffOn_iff (fun q hq => e.mem_source.mpr hq.1.2)).mp
      (hk.mono (fun q hq => ⟨hq.1.1, hq.2⟩)) |>.2
  have hi := ContMDiffOn.integral_smul_continuous hU'
    μ _ hc (fun _ => (1 : ℝ)) continuous_const
  simp only [one_smul] at hi
  apply (hi.contMDiffAt (hU'.mem_nhds ⟨hp, he⟩)).congr_of_eventuallyEq
  filter_upwards [hU'.mem_nhds ⟨hp, he⟩] with q hq
  exact ((e.continuousLinearEquivAt ℝ (b q) hq.2).integral_comp_comm
    (μ := μ) (k q)).symm

/-- The ordinary section case of smooth fiber integration. -/
theorem contMDiffOn_integral_section [I.Boundaryless] [IsManifold I ∞ M]
    {U : Set M} (hU : IsOpen U)
    (μ : Measure N) [IsFiniteMeasure μ] (k : (x : M) → N → W x)
    (hk : ContMDiffOn (I.prod J) (I.prod 𝓘(ℝ, V)) ∞
      (fun p : M × N => (⟨p.1, k p.1 p.2⟩ : TotalSpace V W)) (U ×ˢ univ)) :
    ContMDiffOn I (I.prod 𝓘(ℝ, V)) ∞
      (fun x => (⟨x, ∫ y, k x y ∂μ⟩ : TotalSpace V W)) U :=
  contMDiffOn_integral_section_base hU μ id contMDiffOn_id k hk
end Smooth
end RicciFlow.Bundle
