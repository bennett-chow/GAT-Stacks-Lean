/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.FiniteReductionComponentFrame
import RicciFlow.Geometry.Connection.LocalDiffeomorphTorsion
import RicciFlow.Geometry.Connection.CoframeAtlas

/-! # Actual torsion transfer to the connected finite coframe cover

The local finite coordinate is constant. Hence the actual global frame is
related to an actual local parallel base frame. Lie bracket naturality then
identifies the actual torsion through the original covering differential.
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

/-- The connection constructed from the global lifted frame has the original
base torsion after applying the actual covering differential. -/
theorem mfderiv_component_parallelism_torsion
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : OrthonormalBasis κ ℝ E)
    (z₀ : (A.reductionCore K hK).TotalSpace) :
    let p := fun z : connectedComponent z₀ => (A.reductionCore K hK).proj z
    let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
    letI := coveringChartedSpace (H := H) hp.isLocalHomeomorph
    letI := covering_isManifold hp.isLocalHomeomorph I
    ∀ P : SmoothOrthonormalParallelism I (connectedComponent z₀) κ,
      (∀ i z, mfderiv I I p z (P.frame i z) =
        (A.reductionCoframe K hK z.1.1 z.1.2).symm (b i)) →
      ∀ i j z, mfderiv I I p z (P.connection.torsion z (P.frame i z) (P.frame j z)) =
        A.covariantDerivative.torsion (p z)
          (mfderiv I I p z (P.frame i z)) (mfderiv I I p z (P.frame j z)) := by
  let hp := (A.reduction_connected_component_cover K hK z₀).2.2.2.1
  let := coveringChartedSpace (H := H) hp.isLocalHomeomorph
  let := covering_isManifold hp.isLocalHomeomorph I
  intro p _ P hframe i j z
  have hloc := covering_projection_isLocalDiffeomorph hp.isLocalHomeomorph I
  obtain ⟨l, hl⟩ := A.exists_mem (p z)
  let t := (A.reductionCore K hK).localTriv l
  have ht : ContinuousAt (fun y : (A.reductionCore K hK).TotalSpace => (t y).2) z.1 :=
    (t.continuousAt (by exact hl)).snd
  have hconst : ∀ᶠ y in 𝓝 z, (t y.1).2 = (t z.1).2 :=
    (ht.comp continuous_subtype_val.continuousAt)
      ((isOpen_discrete {(t z.1).2}).mem_nhds (by simp))
  have hnear : ∀ᶠ y in 𝓝 z, p y ∈ A.domain l :=
    hloc.contMDiff.continuous.continuousAt ((A.isOpen_domain l).mem_nhds hl)
  let k : E ≃ₗᵢ[ℝ] E := ((t z.1).2 : K)
  let U (r : κ) (x : M) := (A.coframe l x).symm (k.symm (b r))
  have hU (r : κ) : MDifferentiableAt I I.tangent (T% (U r)) (p z) :=
    ((A.smooth l (k.symm (b r))).contMDiffAt
      ((A.isOpen_domain l).mem_nhds hl)).mdifferentiableAt (by simp)
  have hrel (r : κ) : ∀ᶠ y in 𝓝 z, mfderiv I I p y (P.frame r y) = U r (p y) := by
    filter_upwards [hconst, hnear] with y hy hyl
    rw [hframe, A.reductionCoframe_eq_local K hK l hyl]
    simp only [LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply]
    change (A.coframe l (p y)).symm (((t y.1).2 : E ≃ₗᵢ[ℝ] E).symm (b r)) = _
    rw [hy]
  have hA := A.hasLocallyConstantTransitions_of_finite K (Set.toFinite _) hK
  exact hloc.mfderiv_torsion_of_related_parallel_fields P.connection A.covariantDerivative
    ((P.frame i).contMDiff.mdifferentiableAt (by simp))
    ((P.frame j).contMDiff.mdifferentiableAt (by simp)) (hU i) (hU j)
    (hrel i) (hrel j) (P.parallel i z) (P.parallel j z)
    (A.covariantDerivative_frame_eq_zero hA l (k.symm (b i)) hl)
    (A.covariantDerivative_frame_eq_zero hA l (k.symm (b j)) hl)

end MetricFiberInstances
end FiberBundle.SmoothCoframeAtlas
