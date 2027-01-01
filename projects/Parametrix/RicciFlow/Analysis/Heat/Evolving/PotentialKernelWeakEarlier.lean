/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelRestriction
import RicciFlow.Analysis.Heat.Evolving.PotentialSolutionUniformInitial
import RicciFlow.Geometry.Metric.Family.CompactTestLaplacianBound
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# The proved classical core of the original heat-kernel endpoint

This records exactly the currently constructed classical fields in the original
kernel interface. It is not the full IsEvolvingHeatKernel contract: joint
spacetime smoothness, strict positivity, adjoint laws, smooth initial data and
the two weak diagonal laws are deliberately not asserted here.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

variable [I.Boundaryless]
open RicciFlow.Geometry.Metric.Family RicciFlow.Analysis.Parabolic

/-- Actual continuous-data evolution approaches its input uniformly in space
and uniformly over all initial times in the original compact slab. Only the
original local metric hypothesis and the constructed solution field are used. -/
theorem IsClassicalPotentialKernelCore.uniform_short_time
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) (φ : M → ℝ) (hφ : Continuous φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ico a b, ∀ t ∈ Icc s b, t - s < δ → ∀ x,
      dist (kernelEvolution g K s φ t x) (φ x) < ε := by
  intro ε hε
  obtain ⟨δ, hδ, hshort⟩ := potential_solutions_uniform_short_time g Q hab hg
    (PotentialLocallySmoothOn.continuousOn hQ) φ hφ ε hε
  exact ⟨δ, hδ, fun s hs => hshort s hs _ (hK.solvesContinuousData s hs φ hφ)⟩

/-- The original earlier-time diagonal law holds uniformly in the output
point. It requires neither an adjoint equation nor earlier-pole differentiability. -/
theorem IsClassicalPotentialKernelCore.uniform_weak_earlier
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) {t : ℝ} (ht : t ∈ Ioc a b)
    (φ : M → ℝ) (hφ : Continuous φ) :
    TendstoUniformly (fun s x => ∫ y, K x t y s * φ y ∂sliceVolume g s)
      φ (𝓝[Ico a t] t) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hshort⟩ := hK.uniform_short_time (ht.1.trans_le ht.2) hg hQ φ hφ ε hε
  have hgapt : Tendsto (fun s : ℝ => t - s) (𝓝[Ico a t] t) (𝓝 0) := by
    have h : Tendsto (fun s : ℝ => t - s) (𝓝 t) (𝓝 (t - t)) :=
      tendsto_const_nhds.sub tendsto_id
    simpa only [sub_self] using h.mono_left nhdsWithin_le_nhds
  have hgap : ∀ᶠ s in 𝓝[Ico a t] t, t - s < δ := hgapt.eventually (gt_mem_nhds hδ)
  filter_upwards [self_mem_nhdsWithin, hgap] with s hs hst
  intro x
  have hh := hshort s ⟨hs.1, hs.2.trans_le ht.2⟩ t ⟨hs.2.le, ht.2⟩ hst x
  simpa only [kernelEvolution, ite_eq_right hs.2.ne', dist_comm] using hh

/-- Precisely the original weakEarlier field, for the original earlier
Riemannian volume and original one-sided filter. -/
theorem IsClassicalPotentialKernelCore.weakEarlier
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalPotentialKernelCore g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : PotentialLocallySmoothOn (I := I) Q a b) {t : ℝ} (ht : t ∈ Ioc a b)
    (x : M) (φ : M → ℝ) (hφ : Continuous φ) :
    Tendsto (fun s => ∫ y, K x t y s * φ y ∂sliceVolume g s)
      (𝓝[Ico a t] t) (𝓝 (φ x)) :=
  (hK.uniform_weak_earlier hg hQ ht φ hφ).tendsto_at x

end RicciFlow.Analysis.Heat.Evolving
