/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.VolumeControlledClosedCores
import RicciFlow.Analysis.Heat.Evolving.CoveredKernelCompactData
import RicciFlow.Analysis.Heat.Evolving.CompactDataJointSmooth

/-! # A two-time heat kernel under a bound on the rate of volume change -/

noncomputable section
open Set Manifold DifferentialGeometry MeasureTheory Function
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The regularity, mass and PDE properties of an off-diagonal kernel needed
to represent heat and conjugate heat on a complete steady flow. -/
structure VolumeControlledKernel (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (K : KernelFunction M) : Prop where
  nonneg : ∀ q ∈ kernelDomain M a b, 0 ≤ kernelUncurry K q
  smooth : ContMDiffOn ((𝓘(ℝ, ℝ).prod I).prod (𝓘(ℝ, ℝ).prod I)) 𝓘(ℝ) ∞
    (kernelUncurry K) (kernelDomain M a b)
  earlierMass : ∀ s t, a ≤ s → s < t → t ≤ b → ∀ x,
    Integrable (fun y => K x t y s) (riemannianVolumeMeasure I M (g s)) ∧
      (∫ y, K x t y s ∂riemannianVolumeMeasure I M (g s)) ≤ 1
  forward : ∀ q ∈ kernelDomain M a b,
    HasDerivWithinAt (fun r => K q.1.2 r q.2.2 q.2.1)
      (laplacian (LeviCivita (g q.1.1)) (g q.1.1)
        (fun x => K x q.1.1 q.2.2 q.2.1) q.1.2) (Icc q.2.1 b) q.1.1
  adjoint : ∀ q ∈ kernelDomain M a b,
    HasDerivWithinAt (fun r => K q.1.2 q.1.1 q.2.2 r)
      (-laplacian (LeviCivita (g q.2.1)) (g q.2.1)
          (fun y => K q.1.2 q.1.1 y q.2.1) q.2.2 -
        volumeRateWithin g a b q.2.1 q.2.2 * kernelUncurry K q) (Icc a q.1.1) q.2.1
  compactData : ∀ f : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → HasCompactSupport f →
    ∀ s, a ≤ s → s ≤ b →
      IsHeatSolution g s b f (compactDataEvolution g K s f) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ Icc s b, ∀ x, |compactDataEvolution g K s f t x| ≤ D

/-- Volume variation alone suffices to construct the jointly smooth
off-diagonal kernel with both equations on the original manifold. -/
theorem exists_volumeControlledKernel_of_volumeRateBound [PreconnectedSpace M]
    (p : M) (hn : 0 < Module.finrank ℝ E) {a b : ℝ} (hab : a < b)
    (g : ℝ → SmoothRiemannianMetric I M) (hg : LocallySmoothOn g univ)
    {C : ℝ} (hC : 0 ≤ C)
    (hvol : ∀ t ∈ Icc a b, ∀ x : M, |volumeRateWithin g a b t x| ≤ C) :
    ∃ K : KernelFunction M, VolumeControlledKernel g a b K := by
  classical
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e
  let : J.Boundaryless := RicciFlow.Geometry.Metric.boundaryless_modelChange e
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨L,_,hl,hcover⟩ := RicciFlow.Topology.Manifold.exists_connected_compact_core_exhaustion p
  let A : ∀ i, ClosedKernelCore.{u} J g a b (L i) C := fun i =>
    Classical.choice (exists_closed_kernel_core_of_volumeRateBound p (hl i).1
      (hl i).2.1.isPreconnected (hl i).2.2 hn hab g hg hC hvol)
  obtain ⟨_,_,_,_,K,_,_,_,_,h₀,_,hm,_,hs,he,_,_,_,hdata⟩ :=
    exists_covered_kernel_limit_with_compact_data hn hab (hg.mono (subset_univ _)) hC L A hcover
  exact ⟨K,h₀,hs,hm,fun q hq => (he q hq).1,fun q hq => (he q hq).2,hdata⟩

end RicciFlow.Analysis.Heat.Evolving
