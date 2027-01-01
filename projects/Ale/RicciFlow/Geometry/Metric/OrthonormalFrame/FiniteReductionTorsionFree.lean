/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponentSymmetry
import RicciFlow.Geometry.Connection.ParallelFrameCurvature
import RicciFlow.Geometry.Connection.LowDimension

/-! # The exact torsion-free parallelism on a low-dimensional finite reduction

The transparent contract retains the canonical connected cover, original
pullback metric, actual projected frame, smooth flat connection and original
deck matrices. Dimension at most one forces the actual torsion to vanish.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature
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

/-- The same canonical connected finite cover carries the exact original
pullback metric, projected parallel frame, zero torsion and curvature, and
constant original orthogonal deck action. -/
def HasTorsionFreeComponentParallelism
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore J hJ).TotalSpace) (g : SmoothRiemannianMetric I M) : Prop :=
    let proj := fun z : connectedComponent z₀ => (A.reductionCore J hJ).proj z
    let hp := (A.reduction_connected_component_cover J hJ z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    ∃ P : SmoothOrthonormalParallelism I (connectedComponent z₀) κ,
      ∃ hP : CovariantDerivative.ContMDiffCovariantDerivative P.connection ∞,
        P.metric = localPullMetric g proj
          (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I) ∧
        (∀ i z, mfderiv I I proj z (P.frame i z) =
          (A.reductionCoframe J hJ z.1.1 z.1.2).symm (b i)) ∧
        P.connection.torsion = 0 ∧
        (letI := hP; ∀ z, riemannOp P.connection z = 0) ∧
        ∀ a : A.componentDeckSubgroup J hJ z₀,
          let τ := A.componentDeckDiffeomorph J hJ z₀ a
          (∀ z v w, P.metric.inner (τ z) (mfderiv I I τ z v) (mfderiv I I τ z w) =
            P.metric.inner z v w) ∧
          ∀ i z, mfderiv I I τ z (P.frame i z) =
            ∑ j, (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j • P.frame j (τ z)

/-- Finite orthogonal transitions in dimension at most one produce an actual
smooth flat torsion-free parallelism on the original connected reduction cover. -/
theorem hasTorsionFreeComponentParallelism_of_finrank_le_one
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore J hJ).TotalSpace) (g : SmoothRiemannianMetric I M)
    (hinner : ∀ x v w, g.inner x v w = inner ℝ v w)
    (hdim : Module.finrank ℝ E ≤ 1) :
    A.HasTorsionFreeComponentParallelism J hJ b z₀ g := by
  have hPexists := A.exists_component_parallelism J hJ b z₀ g hinner
  let hp := (A.reduction_connected_component_cover J hJ z₀).2.2.2.1
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let := covering_isManifold hp.isLocalHomeomorph I
  rcases hPexists with ⟨P, hmetric, hframe, hP⟩
  let := hP
  refine ⟨P, hP, hmetric, hframe,
    P.connection.torsion_eq_zero_of_finrank_le_one hdim, P.riemannOp_eq_zero, ?_⟩
  exact A.componentDeck_parallelism_symmetry J hJ b z₀ g P hmetric hframe

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas
