/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.TensorNorm
import DifferentialGeometry.Geometry.Metric.Family.InverseMetric.Regularity
import DifferentialGeometry.Bundle.PartialMfderiv.Basic
import DifferentialGeometry.Geometry.Metric.Family.JointSmoothness

/-!
# Joint gradient regularity on arbitrary time sets

The local metric-sharp proof works without openness in time.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Bundle Set Filter Manifold
open scoped ContDiff Topology Manifold BigOperators
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle
namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Raising a smooth covector with the actual inverse metric preserves joint smoothness. -/
theorem metricSharp_jointContMDiffOn_within
    (gfam : ℝ → SmoothRiemannianMetric I M)
    (cv : ℝ → Π b : M, TangentSpace I b →ₗ[ℝ] ℝ) {S : Set ℝ}
    (hinv : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => chartInvGramMatrix (I := I) (gfam p.2) α p.1 i j)
        ((chartAt H α).source ×ˢ S))
    (hcv : ∀ (α : M) (j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => cv p.2 p.1 (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I
          := I) α j p.1))
        ((chartAt H α).source ×ˢ S)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
        (DifferentialGeometry.Geometry.Operator.metricSharp
          (I := I) (gfam p.2) p.1 (cv p.2 p.1)))
      (Set.univ ×ˢ S) := by
  intro p hp
  obtain ⟨_, hps⟩ := hp
  have hlocal := metricSharpChartLocal_jointContMDiffOn (I := I) gfam p.1 cv
    (hinv p.1) (hcv p.1)
  have heqOn : ∀ q ∈ (chartAt H p.1).source ×ˢ S,
      TotalSpace.mk' E (E := fun z : M => TangentSpace I z) q.1
          (metricSharpChartLocal (I := I) (gfam q.2) p.1 (cv q.2) q.1) =
        TotalSpace.mk' E (E := fun z : M => TangentSpace I z) q.1
          (DifferentialGeometry.Geometry.Operator.metricSharp
            (I := I) (gfam q.2) q.1 (cv q.2 q.1)) := by
    rintro q ⟨hqx, _⟩
    have hqbase : q.1 ∈ (trivializationAt E (TangentSpace I) p.1).baseSet := by
      rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]; exact hqx
    rw [metricSharpChartLocal_eq_metricSharp (I := I) (gfam q.2) p.1 (cv q.2) hqbase]
  have hpmem : p ∈ (chartAt H p.1).source ×ˢ S := ⟨mem_chart_source H p.1, hps⟩
  have hnhd : (chartAt H p.1).source ×ˢ S ∈ nhdsWithin p (Set.univ ×ˢ S) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H p.1).source ×ˢ univ,
      (chartAt H p.1).open_source.prod isOpen_univ, ⟨hpmem.1, mem_univ _⟩,
      fun q hq => ⟨hq.1.1, hq.2.2⟩⟩
  have hlocalAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun q : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) q.1
        (metricSharpChartLocal (I := I) (gfam q.2) p.1 (cv q.2) q.1))
      (Set.univ ×ˢ S) p :=
    (hlocal p hpmem).mono_of_mem_nhdsWithin hnhd
  refine hlocalAt.congr_of_eventuallyEq ?_ (heqOn p hpmem).symm
  filter_upwards [hnhd] with q hq using (heqOn q hq).symm

/-- Joint gradient regularity on arbitrary time sets, including endpoints. -/
theorem contMDiffOn_gradient_family
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (J ×ˢ univ))
    {u : ℝ → M → ℝ}
    (hu : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry u) (J ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : ℝ × M => (⟨p.2, gradientFun (g p.1) (u p.1) p.2⟩ : TangentBundle I M))
      (J ×ˢ univ) := by
  let cv := fun t x => (mvfderiv (I := I) (u t) x).toLinearMap
  have hcv (α : M) (j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : M × ℝ => cv p.2 p.1 (chartBasisVecFiber α j p.1))
        ((chartAt H α).source ×ˢ J) := by
    intro p hp
    have hX := (chartBasisVec_contMDiffOn (I := I) α j).contMDiffAt
      ((trivializationAt E (TangentSpace I) α).open_baseSet.mem_nhds hp.1)
    have hh := DifferentialGeometry.contMDiffWithinAt_partial_mvfderiv_apply
      (chartAt H α).open_source hp.2 hp.1
      ((hu (p.2, p.1) ⟨hp.2, mem_univ _⟩).mono
        (Set.prod_mono Subset.rfl (subset_univ _))) hX
    exact hh.comp (s := (chartAt H α).source ×ˢ J)
      (f := fun q : M × ℝ => (q.2, q.1)) p
      (contMDiffWithinAt_snd.prodMk contMDiffWithinAt_fst)
      (fun q hq => ⟨hq.2, hq.1⟩)
  have hi (α : M) (i j : Fin (Module.finrank ℝ E)) :
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : M × ℝ => chartInvGramMatrix (g p.2) α p.1 i j)
        ((chartAt H α).source ×ˢ J) :=
    (chartInvGram_jointContMDiffOn g α (chartGramMatrix_joint_contMDiffOn g J hg α) i j).comp
      (f := fun q : M × ℝ => (q.2, q.1))
      (s := (chartAt H α).source ×ˢ J)
      (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun q hq => ⟨hq.2, hq.1⟩)
  have hh := metricSharp_jointContMDiffOn_within g cv hi hcv
  exact hh.comp (f := fun q : ℝ × M => (q.2, q.1)) (s := J ×ˢ univ)
    (contMDiffOn_snd.prodMk contMDiffOn_fst) (fun q hq => ⟨hq.2, hq.1⟩)
end RicciFlow.Geometry.Metric.Family
