/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClassicalKernelCore
import RicciFlow.Analysis.Heat.Evolving.HeatSolutionInitialEstimate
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
open RicciFlow.Geometry.Metric.Family

/-- Actual continuous-data evolution approaches its input uniformly in space
and uniformly over all initial times in the original compact slab. Only the
original local metric hypothesis and the constructed solution field are used. -/
theorem IsClassicalHeatKernelCore.uniform_short_time
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K) (hab : a < b)
    (hg : MetricFamilyLocallySmoothOn g a b) (φ : M → ℝ) (hφ : Continuous φ) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Ico a b, ∀ t ∈ Icc s b, t - s < δ → ∀ x,
      dist (kernelEvolution g K s φ t x) (φ x) < ε := by
  intro ε hε
  obtain ⟨ψ, hψφ, _⟩ := hφ.exists_contMDiff_approx I (⊤ : ℕ∞) continuous_const
    (fun _ => show (0 : ℝ) < ε / 4 by positivity)
  obtain ⟨C, hC, hΔ⟩ := exists_uniform_abs_laplacian_bound_of_compact_test g isCompact_Icc
    (uniqueDiffOn_Icc hab) hg ψ.contMDiff (HasCompactSupport.of_compactSpace _)
  refine ⟨(ε / 2) / (C + 1), by positivity, ?_⟩
  intro s hs t ht hgap x
  have he : ∀ y, |φ y - ψ y| ≤ ε / 4 := fun y => by
    have h := (hψφ y).le
    simpa only [Real.dist_eq, abs_sub_comm] using h
  have hu := (hK.solvesContinuousData s hs φ hφ).abs_sub_test_le
    (ψ.contMDiff.of_le (by simp)) C (ε / 4)
    (fun r hr y => hΔ r ⟨hs.1.trans hr.1.le, hr.2.le⟩ y) he t ht x
  have hb : (C + 1) * (t - s) < ε / 2 := by
    have hh := (lt_div_iff₀ (show 0 < C + 1 by linarith)).mp hgap
    nlinarith
  have htri := abs_sub_le (kernelEvolution g K s φ t x) (ψ x) (φ x)
  have hsmall : |ψ x - φ x| < ε / 4 := by simpa only [Real.dist_eq] using hψφ x
  rw [Real.dist_eq]
  nlinarith [ht.1]

/-- The original earlier-time diagonal law holds uniformly in the output
point. It requires neither an adjoint equation nor earlier-pole differentiability. -/
theorem IsClassicalHeatKernelCore.uniform_weak_earlier
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) {t : ℝ} (ht : t ∈ Ioc a b)
    (φ : M → ℝ) (hφ : Continuous φ) :
    TendstoUniformly (fun s x => ∫ y, K x t y s * φ y ∂sliceVolume g s)
      φ (𝓝[Ico a t] t) := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, hshort⟩ := hK.uniform_short_time (ht.1.trans_le ht.2) hg φ hφ ε hε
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
theorem IsClassicalHeatKernelCore.weakEarlier
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ} {K : KernelFunction M}
    (hK : IsClassicalHeatKernelCore g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b) {t : ℝ} (ht : t ∈ Ioc a b)
    (x : M) (φ : M → ℝ) (hφ : Continuous φ) :
    Tendsto (fun s => ∫ y, K x t y s * φ y ∂sliceVolume g s)
      (𝓝[Ico a t] t) (𝓝 (φ x)) :=
  (hK.uniform_weak_earlier hg ht φ hφ).tendsto_at x

end RicciFlow.Analysis.Heat.Evolving
