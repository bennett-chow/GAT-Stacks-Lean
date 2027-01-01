/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionNormalizedControl
import RicciFlow.Geometry.Connection.QuantitativeLieCoframe

/-! # A quantitative equivariant Lie coframe on the canonical finite cover

This transparent conclusion retains the original smooth flat parallelism and
its projected frame. The normalized geometry and the limiting Lie coframe are
on the very same connected cover; the finite deck rows remain explicit.
-/

noncomputable section
open Bundle Set MeasureTheory
open scoped Manifold ContDiff ENNReal NNReal
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open NormalCoordinates Integral.Measure Geometry.Operator Analysis.Sobolev
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
section MetricFiberInstances
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {ι : Type*} (A : SmoothCoframeAtlas I E (TangentSpace I : M → Type _) ι)
  (J : Subgroup (E ≃ₗᵢ[ℝ] E)) [Finite J]
  (hJ : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ J)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- The original canonical pullback parallelism and one quantitative weak
Lie coframe on its literal normalization, with its actual deck action. -/
def HasQuantitativeLieComponentParallelism
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore J hJ).TotalSpace) (g : SmoothRiemannianMetric I M)
    (B : ℝ) (hB : 0 < B) (ε : ℝ) : Prop :=
    let proj := fun z : connectedComponent z₀ => (A.reductionCore J hJ).proj z
    let hp := (A.reduction_connected_component_cover J hJ z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    letI : CompactSpace (connectedComponent z₀) :=
      (A.reduction_connected_component_cover J hJ z₀).2.2.1
    letI : MeasurableSpace (connectedComponent z₀) := borel _
    letI : BorelSpace (connectedComponent z₀) := ⟨rfl⟩
    ∃ P : SmoothOrthonormalParallelism I (connectedComponent z₀) κ,
      ∃ hP : CovariantDerivative.ContMDiffCovariantDerivative P.connection ∞,
        P.metric = localPullMetric g proj
          (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I) ∧
        (∀ i z, mfderiv I I proj z (P.frame i z) =
          (A.reductionCoframe J hJ z.1.1 z.1.2).symm (b i)) ∧
        (letI := hP; ∀ z, riemannOp P.connection z = 0) ∧
        let Q := P.normalize B hB
        (∀ x y, riemannianEDistOf Q.metric x y ≤ ENNReal.ofReal 1) ∧
        (∀ a : A.componentDeckSubgroup J hJ z₀,
          let τ := A.componentDeckDiffeomorph J hJ z₀ a
          (∀ z v w, Q.metric.inner (τ z) (mfderiv I I τ z v) (mfderiv I I τ z w) =
            Q.metric.inner z v w) ∧
          ∀ i z, mfderiv I I τ z (Q.frame i z) =
            ∑ j, (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j • Q.frame j (τ z)) ∧
        Q.HasQuantitativeEquivariantLieCoframe volume ε (Real.exp 1)

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas
