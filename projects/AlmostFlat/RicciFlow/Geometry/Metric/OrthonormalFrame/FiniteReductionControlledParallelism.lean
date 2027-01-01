/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponentSymmetry
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponentTorsionNorm
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponentDiameter
import RicciFlow.Geometry.Connection.ParallelFrameCurvature

/-! # Controlled parallelism on the actual connected normal coframe cover

The original atlas constructs one actual connected finite cover, global
orthonormal parallel frame and flat connection. Its original pullback metric,
exact degree, diameter, full ordered torsion, and constant deck-frame action
are controlled together on the same witnesses.
-/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Curvature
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

variable [I.Boundaryless]

/-- The same actual connected cover carries a smooth flat orthonormal
parallelism, the original torsion bound, controlled diameter and constant
orthogonal deck action. The covering and its simply transitive finite deck
action are the canonical constructions above, rather than caller inputs. -/
theorem exists_component_parallelism_with_control
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore K hK).TotalSpace) (g : SmoothRiemannianMetric I M)
    (hinner : ∀ x v w, g.inner x v w = inner ℝ v w)
    (q : M) {D ε : ℝ} (hD : 0 < D)
    (hdiam : ∀ x : M, riemannianEDistOf g x q ≤ ENNReal.ofReal D)
    (htor : ∀ l x, x ∈ A.domain l →
      Real.sqrt (∑ i, ∑ j, ‖A.covariantDerivative.torsion x
        ((A.coframe l x).symm (b i)) ((A.coframe l x).symm (b j))‖ ^ 2) * D < ε) :
    let p := fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z
    let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    ∃ P : SmoothOrthonormalParallelism I (connectedComponent z₀) κ,
      ∃ hP : CovariantDerivative.ContMDiffCovariantDerivative P.connection ∞,
        P.metric = localPullMetric g p
          (covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I) ∧
        (∀ i z, mfderiv I I p z (P.frame i z) =
          (A.reductionCoframe K hK z.1.1 z.1.2).symm (b i)) ∧
        (letI := hP; ∀ z, riemannOp P.connection z = 0) ∧
        (∀ x y, riemannianEDistOf P.metric x y ≤
          ENNReal.ofReal (4 * (Nat.card (A.componentDeckSubgroup K hK z₀) : ℝ) * D)) ∧
        (∀ z, Real.sqrt (∑ i, ∑ j, P.metric.inner z
          (P.connection.torsion z (P.frame i z) (P.frame j z))
          (P.connection.torsion z (P.frame i z) (P.frame j z))) * D < ε) ∧
        ∀ a : A.componentDeckSubgroup K hK z₀,
          let τ := A.componentDeckDiffeomorph K hK z₀ a
          (∀ z v w, P.metric.inner (τ z) (mfderiv I I τ z v) (mfderiv I I τ z w) =
            P.metric.inner z v w) ∧
          ∀ i z, mfderiv I I τ z (P.frame i z) =
            ∑ j, (b.repr ((a.1 : E ≃ₗᵢ[ℝ] E) (b i))) j • P.frame j (τ z) := by
  have hmem : ∀ x : M, ∃ l, x ∈ A.domain l := A.exists_mem
  have hPexists := A.exists_component_parallelism K hK b z₀ g hinner
  let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let := covering_isManifold hp.isLocalHomeomorph I
  intro p _
  rcases hPexists with ⟨P, hmetric, hframe, hP⟩
  let := hP
  refine ⟨P, hP, hmetric, hframe, P.riemannOp_eq_zero, ?_, ?_, ?_⟩
  · intro x y
    have hd := A.riemannianEDistOf_component_le K hK z₀ g q hD hdiam x y
    exact (congrArg (fun m : SmoothRiemannianMetric I (connectedComponent z₀) =>
      riemannianEDistOf m x y) hmetric).trans_le hd
  · intro z
    let l : ι := Classical.choose (hmem (p z))
    have hl : p z ∈ A.domain l := Classical.choose_spec (hmem (p z))
    have he := A.sum_metric_component_parallelism_torsion_eq K hK b z₀ g hinner
      P hmetric hframe l z
    exact (congrArg (fun t => Real.sqrt t * D) he).trans_lt (htor l _ hl)
  · exact A.componentDeck_parallelism_symmetry K hK b z₀ g P hmetric hframe

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas
