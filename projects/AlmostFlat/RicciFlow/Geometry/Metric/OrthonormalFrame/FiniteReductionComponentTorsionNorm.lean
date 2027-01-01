/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponentTorsion
import RicciFlow.Analysis.InnerProductSpace.BilinearHilbertSchmidt

/-! # Full ordered torsion norm on the actual connected finite cover

The literal pullback metric and actual torsion projection preserve the full
ordered tensor norm. Orthogonal basis independence is exact, without a
factorial normalization or a dimension loss.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [ConnectedSpace M]
section MetricFiberInstances

-- Lean scopes instance erasure to this section.
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [IsContMDiffRiemannianBundle I ∞ E (TangentSpace I : M → Type _)]
  {ι : Type*} (A : SmoothCoframeAtlas I E (TangentSpace I : M → Type _) ι)
  (K : Subgroup (E ≃ₗᵢ[ℝ] E)) [Finite K]
  (hK : ∀ i j x, x ∈ A.domain i → x ∈ A.domain j →
    (A.coframe i x).symm.trans (A.coframe j x) ∈ K)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The actual connected-cover torsion has the original full ordered norm
in any original coframe. This is equality for the original supplied metric. -/
theorem sum_metric_component_parallelism_torsion_eq
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore K hK).TotalSpace) (g : SmoothRiemannianMetric I M)
    (hinner : ∀ x v w, g.inner x v w = inner ℝ v w) :
    let p := fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z
    let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    ∀ P : SmoothOrthonormalParallelism I (connectedComponent z₀) κ,
      P.metric = localPullMetric g p
        (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I) →
      (∀ i z, mfderiv I I p z (P.frame i z) =
        (A.reductionCoframe K hK z.1.1 z.1.2).symm (b i)) →
      ∀ l z, (∑ i, ∑ j, P.metric.inner z
          (P.connection.torsion z (P.frame i z) (P.frame j z))
          (P.connection.torsion z (P.frame i z) (P.frame j z))) =
        ∑ i, ∑ j, ‖A.covariantDerivative.torsion (p z)
          ((A.coframe l (p z)).symm (b i)) ((A.coframe l (p z)).symm (b j))‖ ^ 2 := by
  let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let := covering_isManifold hp.isLocalHomeomorph I
  intro p _ P hmetric hframe l z
  have hloc := covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I
  have ht := A.mfderiv_component_parallelism_torsion K hK b z₀ P hframe
  have hi (i j : κ) : P.metric.inner z
      (P.connection.torsion z (P.frame i z) (P.frame j z))
      (P.connection.torsion z (P.frame i z) (P.frame j z)) =
      ‖A.covariantDerivative.torsion (p z)
        ((A.reductionCoframe K hK z.1.1 z.1.2).symm (b i))
        ((A.reductionCoframe K hK z.1.1 z.1.2).symm (b j))‖ ^ 2 := by
    have hm := congrArg (fun m : SmoothRiemannianMetric I (connectedComponent z₀) =>
      m.inner z (P.connection.torsion z (P.frame i z) (P.frame j z))
        (P.connection.torsion z (P.frame i z) (P.frame j z))) hmetric
    apply hm.trans
    change g.inner (p z)
      (mfderiv I I p z (P.connection.torsion z (P.frame i z) (P.frame j z)))
      (mfderiv I I p z (P.connection.torsion z (P.frame i z) (P.frame j z))) = _
    have ht' := (ht i j z).trans
      (congrArg₂ (fun v w => A.covariantDerivative.torsion (p z) v w)
        (hframe i z) (hframe j z))
    exact (congrArg (fun v => g.inner (p z) v v) ht').trans
      ((hinner _ _ _).trans (real_inner_self_eq_norm_sq _))
  calc
    _ = ∑ i, ∑ j, ‖A.covariantDerivative.torsion (p z)
        ((A.reductionCoframe K hK z.1.1 z.1.2).symm (b i))
        ((A.reductionCoframe K hK z.1.1 z.1.2).symm (b j))‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hi i j
    _ = _ := by
      let B := A.covariantDerivative.torsion (p z)
      have hQ := B.bilinearHilbertSchmidtNorm_sq_eq_sum
        (b.map (A.reductionCoframe K hK z.1.1 z.1.2).symm)
        (b.map (A.reductionCoframe K hK z.1.1 z.1.2).symm)
      have hL := B.bilinearHilbertSchmidtNorm_sq_eq_sum
        (b.map (A.coframe l (p z)).symm) (b.map (A.coframe l (p z)).symm)
      exact hQ.symm.trans hL

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas
