/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.EuclideanCharts

/-! # Intrinsic closed-time regularity from local original heat charts -/
noncomputable section
open Set Filter Metric Manifold
open DifferentialGeometry.Analysis.Schauder
open scoped ContDiff Manifold Topology
namespace RicciFlow.Geometry.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Local smooth original Euclidean cylinders around every positive-time point
imply intrinsic joint smoothness on the whole original positive-time slab,
including its final face. Each local lower time is strictly below the point. -/
theorem contMDiffOn_of_local_closed_heat_charts
    (u : ℝ → M → ℝ) {s b : ℝ}
    (hu : ∀ t ∈ Ioc s b, ∀ x : M, ∃ c r : ℝ, c < t ∧ 0 < r ∧
      ContDiffOn ℝ ∞ (Function.uncurry (parabolicEuclideanChartRepresentation I x u))
        (Icc c b ×ˢ ball (toEuclidean (extChartAt I x x)) r)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (Ioc s b ×ˢ univ) := by
  intro p hp
  obtain ⟨c, r, hct, hr, hsm⟩ := hu p.1 hp.1 p.2
  let e := (OpenPartialHomeomorph.refl ℝ).prod (euclideanChart I p.2)
  let D := Icc c b ×ˢ ball (toEuclidean (extChartAt I p.2 p.2)) r
  have hpSource : p ∈ e.source := ⟨mem_univ _, mem_extChartAt_source p.2⟩
  have hpD : e p ∈ D := ⟨⟨hct.le, hp.1.2⟩, mem_ball_self hr⟩
  have he : ContMDiffOn (𝓘(ℝ, ℝ).prod I)
      𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∞ e e.source := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk
      ((euclideanChart_contMDiffOn p.2).comp contMDiffOn_snd (fun _ hq => hq.2))
  have hc := (he p hpSource).contMDiffAt (e.open_source.mem_nhds hpSource)
  have hball : e ⁻¹' (univ ×ˢ ball (toEuclidean (extChartAt I p.2 p.2)) r) ∈ 𝓝 p :=
    hc.continuousAt.preimage_mem_nhds ((isOpen_univ.prod isOpen_ball).mem_nhds
      ⟨mem_univ _, mem_ball_self hr⟩)
  have ht : (fun q : ℝ × M => q.1) ⁻¹' Ioi c ∈ 𝓝 p :=
    (continuous_fst.tendsto p) (Ioi_mem_nhds hct)
  have hne : e.source ∩ e ⁻¹' D ∈ 𝓝[Ioc s b ×ˢ univ] p := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (e.open_source.mem_nhds hpSource),
      nhdsWithin_le_nhds hball, nhdsWithin_le_nhds ht] with q hq hqs hqb hqt
    exact ⟨hqs, ⟨⟨hqt.le, hq.1.2⟩, hqb.2⟩⟩
  have hrep : ContDiffOn ℝ ∞ (Function.uncurry u ∘ e.symm) D := hsm
  have hcomp := (hrep.contMDiffOn (e p) hpD).comp p
    ((he p hpSource).mono (inter_subset_left (t := e ⁻¹' D))) (fun _ hq => hq.2)
  have heq : EqOn (Function.uncurry u) (Function.uncurry u ∘ e.symm ∘ e)
      (e.source ∩ e ⁻¹' D) := fun q hq => congrArg (Function.uncurry u) (e.left_inv hq.1).symm
  exact (hcomp.congr_of_mem (fun _ hq => heq hq) ⟨hpSource, hpD⟩).mono_of_mem_nhdsWithin hne

end RicciFlow.Geometry.Manifold
