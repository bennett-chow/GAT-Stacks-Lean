/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.ConnectedClosedBounds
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

/-! # Connected compact metric families retaining the same connected core -/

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

/-- Connected compact approximants retain the same C, the uniform metric factor
exp(C*(b-a)), and the actual volume-rate bound n*C/2, together with their genuine
time collar and exact core geometry. -/
theorem exists_connected_closed_metric_family_with_analytic_core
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
                K ⊆ U ∧ ∃ Φ : Diffeomorph I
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
  obtain ⟨N, tN, cN, mN, hTN, hCN, hconnN, j, hj, G, hG, hlocG, htime, hvolume,
    hcollar, hGdef, hGderiv, U, V, c, hKU, Φ, hjΦ, hmetric⟩ :=
    exists_connected_closed_metric_family_with_uniform_bounds e hK hKconn p hp hab
      g hg hloc hC hderiv
  let := tN
  let := cN
  let := mN
  let := hTN
  let := hCN
  let := hconnN
  refine ⟨N, tN, cN, mN, hTN, hCN, hconnN, j, hj, G, hG, hlocG, htime, hvolume,
    hcollar, hGdef, hGderiv, U, V, c, hKU, Φ, hjΦ, hmetric, ?_, ?_⟩
  · intro t f x hf
    exact RicciFlow.Geometry.Metric.laplacian_core_eq_of_pullback_metric
      (g t) (G t) U V Φ (hmetric t) f x hf
  · intro _ _ t
    exact (RicciFlow.Geometry.Metric.volume_core_eq_of_pullback_metric
      (g t) (G t) U V Φ (hmetric t)).1
end RicciFlow.Geometry.Metric.Family
