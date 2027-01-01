/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ConnectedClosedNeighborhood
import RicciFlow.Geometry.Metric.Family.ModelTransport
import RicciFlow.Geometry.Metric.ModelTransportCore
import RicciFlow.Geometry.Metric.ImmersionModelTransport
import RicciFlow.Topology.Manifold.ConnectedCoreNeighborhood
import RicciFlow.Geometry.Metric.ImmersionProduct
import DifferentialGeometry.Geometry.Metric.Family.Product
import DifferentialGeometry.Geometry.Metric.Family.Pullback
import DifferentialGeometry.Geometry.Metric.Family.Stationary
import DifferentialGeometry.Geometry.Metric.Euclidean

/-! # Connected compact metric families retaining the same connected core -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff

universe uM
namespace RicciFlow.Geometry.Metric.Family
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Construct a compact family agreeing on one neighborhood of a compact core,
with the same quadratic derivative bound. The actual induced product metric is
retained in the conclusion for later projection and transport arguments. -/
theorem exists_connected_closed_metric_family_in_inner_product_model
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    (e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F)
    {K : Set M} (hK : IsCompact K) (hKconn : IsPreconnected K)
    (p : M) (hp : p ∈ K) {D : RealTimeInterval}
    (g : ℝ → SmoothRiemannianMetric I M) (hg : MetricFamilySmoothOn D g)
    {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ r ∈ D.carrier, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun t => (g t).inner x v v) d D.carrier r ∧
        |d| ≤ C * (g r).inner x v v) :
    ∃ (N : Type uM) (tN : TopologicalSpace N),
      let := tN
      ∃ cN : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) N,
        let := cN
        ∃ mN : IsManifold (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) ∞ N,
          let := mN
          ∃ hTN : T2Space N,
            let := hTN
            CompactSpace N ∧ ConnectedSpace N ∧
            ∃ (j : N → M × ℝ)
              (hj : IsSmoothEmbedding
                (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e)
                (I.prod 𝓘(ℝ, ℝ)) ∞ j)
              (G : ℝ → SmoothRiemannianMetric
                (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) N),
              MetricFamilySmoothOn D G ∧
              (∀ t, G t = immersionInducedMetric ((g t).prod (euclideanMetric (E := ℝ)))
                hj.isImmersion) ∧
              (∀ r ∈ D.carrier, ∀ x : N,
                ∀ v : TangentSpace
                  (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) x,
                ∃ d : ℝ, HasDerivWithinAt (fun t => (G t).inner x v v) d D.carrier r ∧
                  |d| ≤ C * (G r).inner x v v) ∧
              ∃ (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N) (c : ℝ),
                K ⊆ U ∧ ∃ Φ : Diffeomorph I
                  (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) U V ∞,
                  (∀ x : U, j (Φ x).val = (x.val, c)) ∧
                  ∀ t, Diffeomorph.pullbackMetricCross ((G t).restrictOpen V) Φ =
                    (g t).restrictOpen U := by
  classical
  obtain ⟨N, tN, cN, mN, hTN, hCN, hconnN, j, hj, G, hG, hGdef, hGderiv,
    U, V, c, hKU, Φ, hjΦ, hmetric⟩ :=
    exists_connected_closed_metric_family_of_abs_deriv_le hK hKconn p hp g hg hC hderiv
  let := tN
  let := cN
  let := mN
  let := hTN
  let := hCN
  let := hconnN
  let J := 𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e
  have hj' := RicciFlow.Geometry.Metric.isSmoothEmbedding_transContinuousLinearEquiv_source hj e
  let G' := fun t => (G t).transContinuousLinearEquiv e
  let Φ' : Diffeomorph I J U V ∞ :=
    Φ.trans (ContinuousLinearEquiv.toTransContinuousLinearEquiv _ V e)
  refine ⟨N, tN, cN, inferInstance, hTN, hCN, hconnN, j, hj', G',
    metricFamilySmoothOn_transContinuousLinearEquiv G hG e, ?_,
    quadratic_derivative_bound_transContinuousLinearEquiv G e hGderiv,
    U, V, c, hKU, Φ', hjΦ, ?_⟩
  · intro t
    change (G t).transContinuousLinearEquiv e = _
    rw [hGdef t]
    exact RicciFlow.Geometry.Metric.immersionInducedMetric_transContinuousLinearEquiv
      ((g t).prod (euclideanMetric (E := ℝ))) hj e
  · intro t
    exact RicciFlow.Geometry.Metric.pullback_core_metric_transContinuousLinearEquiv
      (g t) (G t) e U V Φ (hmetric t)
end RicciFlow.Geometry.Metric.Family
