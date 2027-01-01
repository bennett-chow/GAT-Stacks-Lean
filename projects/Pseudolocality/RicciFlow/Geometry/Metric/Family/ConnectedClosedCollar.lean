/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ConnectedClosedInnerProduct
import RicciFlow.Geometry.Metric.Family.EndpointPullback
import RicciFlow.Geometry.Metric.Family.Extension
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
open Bundle Set Manifold DifferentialGeometry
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

/-- The same connected compact induced family has an ordinary smooth time collar,
constructed from the original local endpoint witnesses. The collar agrees with
the induced family on the whole closed slab; no evolution equation is extended. -/
theorem exists_connected_closed_metric_family_with_collar
    {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F]
    (e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F)
    {K : Set M} (hK : IsCompact K) (hKconn : IsPreconnected K)
    (p : M) (hp : p ∈ K) {a b : ℝ} (hab : a < b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab.le) g)
    (hloc : LocallySmoothOn g (Icc a b))
    {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun t => (g t).inner x v v) d (Icc a b) r ∧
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
              MetricFamilySmoothOn (RealTimeInterval.closed a b hab.le) G ∧
              LocallySmoothOn G (Icc a b) ∧
              (∃ ε : ℝ, 0 < ε ∧ ∃ Gext : ℝ → SmoothRiemannianMetric
                  (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) N,
                ContMDiffOn
                  (𝓘(ℝ, ℝ).prod
                    (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e))
                  ((𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e).prod
                    𝓘(ℝ, F →L[ℝ] F →L[ℝ] ℝ)) ∞
                  (fun z : ℝ × N => (⟨z.2, (Gext z.1).inner z.2⟩ :
                    TotalSpace (F →L[ℝ] F →L[ℝ] ℝ)
                      (fun x => TangentSpace
                        (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) x
                        →L[ℝ] TangentSpace
                        (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) x
                        →L[ℝ] ℝ)))
                  (Ioo (a - ε) (b + ε) ×ˢ univ) ∧
                ∀ t ∈ Icc a b, Gext t = G t) ∧
              (∀ t, G t = immersionInducedMetric ((g t).prod (euclideanMetric (E := ℝ)))
                hj.isImmersion) ∧
              (∀ r ∈ Icc a b, ∀ x : N,
                ∀ v : TangentSpace
                  (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) x,
                ∃ d : ℝ, HasDerivWithinAt (fun t => (G t).inner x v v) d (Icc a b) r ∧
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
    exists_connected_closed_metric_family_in_inner_product_model e hK hKconn p hp
      g hg hC hderiv
  let := tN
  let := cN
  let := mN
  let := hTN
  let := hCN
  let := hconnN
  have hlocG : LocallySmoothOn G (Icc a b) := by
    have heq : G = fun t =>
        immersionInducedMetric ((g t).prod (euclideanMetric (E := ℝ))) hj.isImmersion :=
      funext hGdef
    rw [heq]
    exact locallySmoothOn_immersionInducedMetric_prod g hab hloc hj.isImmersion
  have hcollar :=
    DifferentialGeometry.Geometry.Riemannian.exists_contMDiffOn_metric_family_extension
      a b hab.le G hlocG
  exact ⟨N, tN, cN, mN, hTN, hCN, hconnN, j, hj, G, hG, hlocG, hcollar,
    hGdef, hGderiv, U, V, c, hKU, Φ, hjΦ, hmetric⟩
end RicciFlow.Geometry.Metric.Family
