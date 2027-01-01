/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Pseudolocality.Compactness.PointedHarnackConvergence
import RicciFlow.Pseudolocality.Compactness.PointedModelGeometry
import RicciFlow.Analysis.Entropy.SlicePerelmanGeometricConvergence
import RicciFlow.Analysis.Entropy.SlicePerelmanPullback
import RicciFlow.Pseudolocality.Kernel.PotentialConvergence
import RicciFlow.Geometry.Manifold.SpacetimeChartInverse
import RicciFlow.Pseudolocality.Compactness.PointedKernelBounds
import RicciFlow.Geometry.Manifold.CountableBufferedCover
import RicciFlow.Analysis.Parabolic.LocalCylinder.SmoothChartLimits
import RicciFlow.Geometry.Operator.IntrinsicFromParabolicChart
import DifferentialGeometry.Geometry.Operator.Restriction
import RicciFlow.Pseudolocality.Compactness.PointedEuclideanBounds
import RicciFlow.Pseudolocality.Compactness.PointedKernelEquation
import RicciFlow.Pseudolocality.Compactness.PointedKernelMass
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness
import RicciFlow.Analysis.Parabolic.LocalCylinder.UniformSliceMass

/-! # Nonpositivity of the actual Harnack density of the same limit -/
set_option autoImplicit false
noncomputable section
open Bundle Set Filter Manifold TopologicalSpace MeasureTheory DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.Schauder
open DifferentialGeometry.Tensor0SBundle
open RicciFlow.Analysis.Parabolic.LocalCylinder RicciFlow.Geometry.Manifold
open scoped Manifold ContDiff ENNReal Topology BigOperators NNReal
namespace RicciFlow.Pseudolocality.Compactness
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact PointedRiemannianManifold.t2TangentBundle
variable {X : PointedRiemannianSeq.{u, uE, uH} I}
  {g : ∀ i, ℝ → SmoothRiemannianMetric I (X.obj i).M} {T : ℝ} {hT : 0 < T}
private local instance (P : PointedRiemannianManifold I) : MeasurableSpace P.M := borel P.M
private local instance (P : PointedRiemannianManifold I) : BorelSpace P.M := ⟨rfl⟩

private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    SigmaCompactSpace (L.domain k) := isSigmaCompact_iff_sigmaCompactSpace.mp
  (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I (L.domain k).isOpen)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    MeasurableSpace (L.domain k) := borel (L.domain k)
private local instance (L : ClosedPointedFlowLimit X g T hT) (k : ℕ) :
    BorelSpace (L.domain k) := ⟨rfl⟩

private abbrev Ec := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))

open DifferentialGeometry.PDE.RicciFlow.Entropy RicciFlow.Analysis.Calculus.Compactness
open RicciFlow.Analysis.Entropy
open DifferentialGeometry.Tensor.Coordinates

namespace ClosedPointedFlowLimit

/-- Pointwise nonpositivity passes to the actual Harnack density of the same
positive smooth limit, through the original chart convergence. -/
theorem harnack_density_limit_nonpos
    (L : ClosedPointedFlowLimit X g T hT)
    (hg : ∀ i, IsSolutionOn ({ base.metric := g i } :
      SolutionOn (I := I) (M := (X.obj i).M)
        (RealTimeInterval.closed (-T) 0 (by linarith))))
    (u : ∀ i, ℝ → (X.obj i).M → ℝ) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (v : ℝ × L.space.M → ℝ)
    (hu : ∀ i, ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (u i)) (Ioo 0 T ×ˢ univ))
    (hpos : ∀ i t, t ∈ Ioo 0 T → ∀ x, 0 < u i t x)
    (hv : ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ v (Ioo 0 T ×ˢ univ))
    (hvpos : ∀ z ∈ Ioo 0 T ×ˢ univ, 0 < v z)
    (hconv : ∀ c : OpenPartialHomeomorph (ℝ × L.space.M) (ℝ × Ec (E := E)),
      ContMDiffOn 𝓘(ℝ, ℝ × Ec (E := E)) (𝓘(ℝ, ℝ).prod I) ∞ c.symm c.target →
      MapCInfConvergenceOnCompacts (c.target ∩ c.symm ⁻¹' (Ioo 0 T ×ˢ univ))
        (fun n z => u (L.subseq (φ n)) (c.symm z).1 (L.maps.map (φ n) (c.symm z).2))
        (fun z => v (c.symm z)))
    (hV : ∀ i t, t ∈ Ioo 0 T → ∀ x,
      slicePerelmanV (g i (-t)) (u i t) t x ≤ 0) :
    ∀ t ∈ Ioo 0 T, ∀ x : L.space.M,
      slicePerelmanV (L.flow (-t)) (fun y => v (t, y)) t x ≤ 0 := by
  intro t ht x
  obtain ⟨k, hk⟩ := L.covers x
  let p : L.domain k := ⟨x, hk⟩
  let σ := (t + T) / 2
  have hσ : 0 < σ := by dsimp [σ]; linarith [ht.1, ht.2]
  have hσT : σ < T := by dsimp [σ]; linarith [ht.2]
  have htσ : t < σ := by dsimp [σ]; linarith [ht.2]
  have hc := L.original_harnack_density_convergence_in_domain_chart hg u φ hφ v
    hu hpos hv hvpos hconv k p hσ hσT
  have hp : p ∈ (extChartAt I p).source := mem_extChartAt_source p
  have hz : (t, (extChartAt I p) p) ∈ Ioo 0 σ ×ˢ (extChartAt I p).target :=
    ⟨⟨ht.1, htσ⟩, (extChartAt I p).map_source hp⟩
  have hh := tendsto_of_cInf hc hz
  have hx : ((extChartAt I p).symm ((extChartAt I p) p)).val = x := by
    rw [(extChartAt I p).left_inv hp]
  have hle := le_of_tendsto hh (Filter.Eventually.of_forall fun n =>
    hV (L.subseq (φ n)) t ht (L.maps.map (φ n)
      ((extChartAt I p).symm ((extChartAt I p) p)).val))
  simpa only [hx] using hle

end ClosedPointedFlowLimit
end RicciFlow.Pseudolocality.Compactness
