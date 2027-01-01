/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionCoframeAction
import RicciFlow.Geometry.Metric.WeakCoframePresentation
import RicciFlow.Geometry.Manifold.LocalDiffeomorphRegularity
import RicciFlow.Geometry.LieGroup.OrderedNilpotentGroup

/-! # Infranil classification from the actual quantitative finite cover

The canonical component action, its same limiting coframe and its original
projection supply the finite-cover construction. The conclusion retains an
ordinary simply connected nilpotent Lie group of the correct dimension and
an actual affine presentation of the original manifold, with the original
finite orthogonal group's cardinality as translation-index bound.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Bundle Set MeasureTheory Manifold SemidirectProduct LieGroup
open scoped Manifold ContDiff ENNReal
universe u
namespace FiberBundle.SmoothCoframeAtlas
open DifferentialGeometry DifferentialGeometry.Topology.Manifold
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

/-- The actual small quantitative component cover gives an infranil
presentation in the original smooth structure, of the correct dimension and
with translation index at most the original finite orthogonal group order. -/
theorem exists_infranilPresentation_of_quantitative_component
    {κ : Type u} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore J hJ).TotalSpace) (g : SmoothRiemannianMetric I M)
    (scale : ℝ) (hscale : 0 < scale)
    (h : A.HasQuantitativeLieComponentParallelism J hJ b z₀ g scale hscale
      (min (1 / 4096) (InnerProductSpace.operatorExpRadius (Fintype.card κ) / 64))) :
    ∃ N : SimplyConnectedNilpotentGroup.{u},
      Module.finrank ℝ N.Model = Fintype.card κ ∧
        ∃ S : InfranilPresentation N.model N.Group I M,
          (translationKernel S.affineGroup).index ≤ Nat.card J := by
  have hactual := A.exists_component_equivariant_lie_coframe J hJ b z₀ g scale hscale _ h
  let hc := A.reduction_connected_component_cover J hJ z₀
  let hp := hc.2.2.2.1
  let _ := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let _ := covering_isManifold hp.isLocalHomeomorph I
  let _ : CompactSpace (connectedComponent z₀) := hc.2.2.1
  let _ : ConnectedSpace (connectedComponent z₀) := hc.2.1
  let _ : MeasurableSpace (connectedComponent z₀) := borel _
  let _ : BorelSpace (connectedComponent z₀) := ⟨rfl⟩
  let _ := A.componentDeckMulAction J hJ z₀
  let _ := A.componentDeck_contMDiffConstSMul J hJ z₀
  obtain ⟨P, _, _, _, _, hdiam, B, hskew, hjac, hnorm, omega, hweak, hcompare, hsym⟩ := hactual
  let Q := P.normalize scale hscale
  let coeff (a : A.componentDeckSubgroup J hJ z₀) :=
    (A.componentDeckCoefficientHom J hJ b z₀ a).toContinuousLinearEquiv
  have htransform (a : A.componentDeckSubgroup J hJ z₀) (x : connectedComponent z₀) :
      (omega (a • x)).toContinuousLinearMap.comp
        (mfderiv I I (fun y : connectedComponent z₀ => a • y) x) =
          (coeff a).toContinuousLinearMap.comp (omega x).toContinuousLinearMap :=
    (hsym a).2 x
  have hsmall : ‖B‖ ≤ min (1 / 4096)
      (InnerProductSpace.operatorExpRadius (Module.finrank ℝ (EuclideanSpace ℝ κ)) / 64) := by
    simpa only [finrank_euclideanSpace] using hnorm
  obtain ⟨s, hnil, S, hindex⟩ :=
    ContinuousLinearMap.exists_infranilPresentation_of_small_normalized_weak_coframe_cover
      (μ := volume) Q.metric B hskew hjac omega (fun p => (hweak p).1)
      (fun p => (hweak p).2) (fun x v => (hcompare x v).2) hdiam hsmall coeff htransform
      (fun z : connectedComponent z₀ => (A.reductionCore J hJ).proj z)
      (A.componentDeck_isQuotientCoveringMap J hJ z₀)
      ((covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I).of_le (by simp))
      ⟨z₀, mem_connectedComponent⟩
  let _ := B.lieRingOfSkewJacobi hskew hjac
  let _ := B.lieAlgebraOfSkewJacobi hskew hjac
  let _ := hnil
  refine ⟨s.toSimplyConnectedNilpotentGroup, ?_, S, ?_⟩
  · simpa only [finrank_euclideanSpace] using s.finrank_toSimplyConnectedNilpotentGroup
  · exact hindex.trans (Nat.card_le_card_of_injective
      (fun a : A.componentDeckSubgroup J hJ z₀ => (a : J)) Subtype.val_injective)

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas
