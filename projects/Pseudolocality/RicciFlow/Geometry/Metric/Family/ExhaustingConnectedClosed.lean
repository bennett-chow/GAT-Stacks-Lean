/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ConnectedClosedAnalytic
import RicciFlow.Topology.Manifold.ConnectedCompactCores
import RicciFlow.Geometry.Metric.CoreAnalyticTransport
import RicciFlow.Geometry.Metric.Family.VolumeRateBound
import RicciFlow.Geometry.Metric.Family.UniformTemporalBounds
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

/-! # Exhausting connected compact metric families with exact core geometry -/

noncomputable section
open MeasureTheory Bundle Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving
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

/-- One connected compact exhaustion has connected closed approximants in a canonical
inner-product model, retaining the original graph and induced metric, all temporal bounds,
an ordinary smooth collar, and exact core Laplacian and volume identities. -/
theorem exists_exhausting_connected_closed_metric_families
    [PreconnectedSpace M] (p : M) {a b : ℝ} (hab : a < b)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hg : MetricFamilySmoothOn (RealTimeInterval.closed a b hab.le) g)
    (hloc : LocallySmoothOn g (Icc a b))
    {C : ℝ} (hC : 0 ≤ C)
    (hderiv : ∀ r ∈ Icc a b, ∀ x : M, ∀ v : TangentSpace I x,
      ∃ d : ℝ, HasDerivWithinAt (fun t => (g t).inner x v v) d (Icc a b) r ∧
        |d| ≤ C * (g r).inner x v v) :
    let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
    let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
    ∃ K : ℕ → Set M, Monotone K ∧
      (∀ i, IsCompact (K i) ∧ IsConnected (K i) ∧ p ∈ K i) ∧
      (∀ L : Set M, IsCompact L → ∃ k, ∀ i ≥ k, L ⊆ interior (K i)) ∧
      ∀ i : ℕ,
    ∃ (N : Type uM) (tN : TopologicalSpace N),
      let := tN
      ∃ cN : ChartedSpace (Fin (Module.finrank ℝ E) → ℝ) N,
        let := cN
        ∃ mN : IsManifold (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) ∞ N,
          let := mN
          ∃ hTN : T2Space N,
            let := hTN
            ∃ hCN : CompactSpace N,
            let := hCN
            ConnectedSpace N ∧
            ∃ (j : N → M × ℝ)
              (hj : IsSmoothEmbedding
                (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e)
                (I.prod 𝓘(ℝ, ℝ)) ∞ j)
              (G : ℝ → SmoothRiemannianMetric
                (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) N),
              MetricFamilySmoothOn (RealTimeInterval.closed a b hab.le) G ∧
              LocallySmoothOn G (Icc a b) ∧
              (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ x : N,
                ∀ v : TangentSpace
                  (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) x,
                Real.exp (-(C * (b - a))) * (G t).inner x v v ≤ (G s).inner x v v ∧
                (G s).inner x v v ≤ Real.exp (C * (b - a)) * (G t).inner x v v) ∧
              (∀ t ∈ Icc a b, ∀ x : N,
                |volumeRateWithin G a b t x| ≤ (Module.finrank ℝ E : ℝ) * C / 2) ∧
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
                K i ⊆ U ∧ ∃ Φ : Diffeomorph I
                  (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) U V ∞,
                  (∀ x : U, j (Φ x).val = (x.val, c)) ∧
                  (∀ t, Diffeomorph.pullbackMetricCross ((G t).restrictOpen V) Φ =
                    (g t).restrictOpen U) ∧
                  (∀ t (f : V → ℝ) (x : U),
                    ContMDiffAt
                      (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e)
                      𝓘(ℝ, ℝ) 2 f (Φ x) →
                    laplacian (LeviCivita ((g t).restrictOpen U))
                      ((g t).restrictOpen U) (f ∘ Φ) x =
                    laplacian (LeviCivita ((G t).restrictOpen V))
                      ((G t).restrictOpen V) f (Φ x)) ∧
                  (let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
                     (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen I U.isOpen)
                   let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
                     (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen
                       (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e) V.isOpen)
                   ∀ t, riemannianVolumeMeasure I U ((g t).restrictOpen U) =
                     @Measure.map V U (borel V) (borel U) (Φ.symm : V → U)
                       (riemannianVolumeMeasure
                         (𝓘(ℝ, Fin (Module.finrank ℝ E) → ℝ).transContinuousLinearEquiv e)
                         V ((G t).restrictOpen V))) := by
  classical
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  let e : (Fin (Module.finrank ℝ E) → ℝ) ≃L[ℝ] F :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin (Module.finrank ℝ E) => ℝ)).symm
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace H M
  obtain ⟨K, hmono, hcores, hcover⟩ :=
    RicciFlow.Topology.Manifold.exists_connected_compact_core_exhaustion p
  refine ⟨K, hmono, hcores, hcover, fun i => ?_⟩
  exact exists_connected_closed_metric_family_with_analytic_core e (hcores i).1
    (hcores i).2.1.isPreconnected p (hcores i).2.2 hab g hg hloc hC hderiv
end RicciFlow.Geometry.Metric.Family
