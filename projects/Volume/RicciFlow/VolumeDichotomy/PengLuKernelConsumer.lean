/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.CanonicalInnerKernelLimit
import RicciFlow.VolumeDichotomy.PengLuCompactnessTheorem

/-! # Compact convergence of the original closed rows to the chosen minimal density -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2
  PointedFlowData.topology PointedFlowData.charted PointedFlowData.smooth
  PointedFlowData.sigmaCompact PointedFlowData.t2
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

namespace CandidateCanonicalLimitWitness

variable (W : CandidateCanonicalLimitWitness (N := N) g f hn o)

/-- The original inner kernel comparison now needs only the separate probability and
minimality inputs for the chosen model kernel. -/
theorem scalar_inner_kernel_uniform_of_minimal
    (μ : M → ℝ → Measure M) (hprob : ∀ x t, IsProbabilityMeasure (μ x t))
    (hmin : HasMinimalRescaledPoleKernels hn μ) (n : ℕ) {q h : ℝ} (hq : 0 < q)
    (hh : h ≤ q / 2) (hh₀ : 0 < h)
    (V : ClosedPoleSlabTail W.source (2 * scalarSourceDepth n q + 1) 1 zero_le_one) (p : M) :
    let l := -((n : ℝ) + 1)
    let d := 2 * scalarSourceDepth n q + 1
    let Φ := W.scalarComparisonMap d V
    let K := fun j => V.scalarDiagonalKernel ((W.tail d).offset+j) hq hh
    ∃ k : ℝ → M → ℝ, IsMinimalConjugateDensity (localSignScaledMetric hn q hq) l h p
      (transportedPoleMeasure hn μ q h p) k ∧
      ∀ C : Set M, IsCompact C → ∀ a b : ℝ, Icc a b ⊆ Ioo l h → ∀ η : ℝ, 0 < η →
        ∀ᶠ j in atTop, ∀ s ∈ Icc a b, ∀ y ∈ C, |K j (Φ j p) h (Φ j y) s - k s y| < η :=
  W.scalar_inner_kernel_uniform (pengLu_conjugate_kernel_compactness E M N)
    μ hprob hmin n hq hh hh₀ V p

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
