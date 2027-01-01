/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PotentialKernelInitialGenerator

/-!
# Genuine differentiated potential equations at closed initial slices

Every actual one-sided time jet exists. Differentiating the actual equation
within the original slab gives its canonical generator jet at each order.
-/

set_option autoImplicit false
noncomputable section
open Set Filter Bundle Manifold MeasureTheory
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator RicciFlow.Geometry.Operator
open RicciFlow.Analysis.Parabolic
namespace RicciFlow.Analysis.Heat.Evolving
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every actual time jet is continuous through both closed faces and
satisfies the differentiated generator equation there. These are genuine
within derivatives of the original evolution, including at the initial time. -/
theorem IsEvolvingPotentialKernel.iterated_evolution_generator
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (n : ℕ) (x : M) :
    ContinuousOn (iteratedDerivWithin n (fun r => kernelEvolution g K s φ r x) (Icc s b))
      (Icc s b) ∧
    ∀ t ∈ Icc s b,
      HasDerivWithinAt
        (iteratedDerivWithin n (fun r => kernelEvolution g K s φ r x) (Icc s b))
        (iteratedDerivWithin n (fun r => laplacianSubPotential (g r) (Q r)
          (kernelEvolution g K s φ r) x) (Icc s b) t) (Icc s b) t := by
  have hm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) ∞ (fun r : ℝ => (r, x)) :=
    contMDiff_id.prodMk contMDiff_const
  have hu := (hK.smoothInitial s hs φ hφ).comp hm.contMDiffOn
    (fun r hr => ⟨hr, mem_univ x⟩)
  have huc : ContDiffOn ℝ ∞ (fun r => kernelEvolution g K s φ r x) (Icc s b) :=
    contMDiffOn_iff_contDiffOn.mp hu
  have huniq := uniqueDiffOn_Icc hs.2
  have he : EqOn (derivWithin (fun r => kernelEvolution g K s φ r x) (Icc s b))
      (fun r => laplacianSubPotential (g r) (Q r) (kernelEvolution g K s φ r) x) (Icc s b) := by
    intro r hr
    exact (hK.smooth_evolution_hasDerivWithinAt hg hQ s hs φ hφ r hr x).derivWithin
      (huniq r hr)
  refine ⟨huc.continuousOn_iteratedDerivWithin (by simp) huniq, ?_⟩
  intro t ht
  have hd := (huc.differentiableOn_iteratedDerivWithin
    (ENat.natCast_lt_of_coe_top_le_withTop le_rfl n) huniq t ht).hasDerivWithinAt
  rw [← iteratedDerivWithin_succ, iteratedDerivWithin_succ',
    iteratedDerivWithin_congr he ht] at hd
  exact hd

/-- The exact higher-time equation can be differentiated in any preferred
spatial chart. In particular its value on the original initial face is the
mixed initial compatibility identity, for every spatial and time order. -/
theorem IsEvolvingPotentialKernel.mixed_initial_generator_identity
    {g : ℝ → SmoothRiemannianMetric I M} {Q : ℝ → M → ℝ} {a b : ℝ}
    {K : KernelFunction M} (hK : IsEvolvingPotentialKernel g Q a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hQ : ContinuousOn (Function.uncurry Q) (Icc a b ×ˢ univ))
    (s : ℝ) (hs : s ∈ Ico a b) (φ : M → ℝ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (n k : ℕ) (center : M) (v : E) :
    iteratedFDeriv ℝ k (fun w => iteratedDerivWithin (n + 1)
      (fun r => kernelEvolution g K s φ r ((extChartAt I center).symm w)) (Icc s b) s) v =
    iteratedFDeriv ℝ k (fun w => iteratedDerivWithin n
      (fun r => laplacianSubPotential (g r) (Q r) (kernelEvolution g K s φ r)
        ((extChartAt I center).symm w)) (Icc s b) s) v := by
  have he (x : M) :
      iteratedDerivWithin (n + 1) (fun r => kernelEvolution g K s φ r x) (Icc s b) s =
      iteratedDerivWithin n (fun r => laplacianSubPotential (g r) (Q r)
        (kernelEvolution g K s φ r) x) (Icc s b) s := by
    rw [iteratedDerivWithin_succ]
    exact ((hK.iterated_evolution_generator hg hQ s hs φ hφ n x).2
      s ⟨le_rfl, hs.2.le⟩).derivWithin ((uniqueDiffOn_Icc hs.2) s ⟨le_rfl, hs.2.le⟩)
  have hef : (fun w => iteratedDerivWithin (n + 1)
      (fun r => kernelEvolution g K s φ r ((extChartAt I center).symm w)) (Icc s b) s) =
      (fun w => iteratedDerivWithin n
        (fun r => laplacianSubPotential (g r) (Q r) (kernelEvolution g K s φ r)
          ((extChartAt I center).symm w)) (Icc s b) s) :=
    funext (fun w => he ((extChartAt I center).symm w))
  rw [hef]

end RicciFlow.Analysis.Heat.Evolving
