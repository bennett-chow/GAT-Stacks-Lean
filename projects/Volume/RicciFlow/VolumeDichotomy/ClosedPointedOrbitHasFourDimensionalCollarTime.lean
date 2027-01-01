/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPhysicalSolitonCollarGeometry
import RicciFlow.VolumeDichotomy.ClosedNativeChartFromKernelEvolutions

/-! # A physical four-dimensional chart time for the pointed metric model -/
noncomputable section
open Set Filter Topology MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness RicciFlow.Geometry
open DifferentialGeometry.Analysis.Parabolic DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact borelOf

private local instance {Z : Type*} [TopologicalSpace Z] (U : TopologicalSpace.Opens Z) :
    MeasurableSpace U := borel U

private local instance {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) Y] [IsManifold (𝓡 4) ∞ Y] [T2Space Y]
    [SigmaCompactSpace Y] (U : TopologicalSpace.Opens Y) : SigmaCompactSpace U :=
  isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 4) U.isOpen)

/-- A pointed metric model whose actual forward and conjugate kernels solve
the two closed-slab equations supplies the dimension-four hit on its prescribed
orbit needed for the full negative-time regularity transfer. -/
theorem original_pointed_orbit_has_four_dimensional_collar_time
    {I : Set ℝ} {hI : IsSolitonTimes I} {F : MetricFlow.{u} I} {μ : F.ConjugateHeatFlow}
    {X : Type u} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (A : SolitonModel hI F μ X) (o : X) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (drift : ∀ (s t : I) (st : s ≤ t), (s : ℝ) ∈ Icc (-3) (-1) →
      (t : ℝ) ∈ Icc (-2) (-1) → ∀ x : X,
      (∫⁻ z, edist (A.phiInv s x) z ∂F.kernel s t st (A.phiInv t x)) ≤
        ENNReal.ofReal ((a + b * dist o x) * Real.sqrt ((t : ℝ) - s)))
    (inc : Ioo (-2 : ℝ) (-1) ⊆ I) (M : PointedRiemannianManifold.{u, 0, 0} (𝓡 4))
    (j : M.M → X) (embed : IsOpenEmbedding j)
    (localMetric : ∀ x : M.M, ∃ B ∈ 𝓝 x, ∀ y ∈ B, ∀ z ∈ B,
      edist (j y) (j z) = riemannianEDistOf M.metric y z)
    (potential : X → ℝ) (smooth : ContMDiff (𝓡 4) 𝓘(ℝ) ∞ (potential ∘ j))
    (sol : gradientRicciSoliton M.metric ⟨potential ∘ j,smooth⟩ 1) :
    let P := LocalSoliton.pointedLocalSolitonChart M j potential smooth
    let K := Ioo (-2 : ℝ) (-1) ∩ Metric.ball (-1 : ℝ) P.δ
    let time (t : K) : I := ⟨t,inc t.2.1⟩
    let slice (t : K) (x : P.U) := A.phiInv (time t) (j (P.flow t x))
    (∀ (s c d : K) (sc : s < c) (cd : c ≤ d) (u : F.Slice (time s) → ℝ),
      Continuous u → (∃ B : ℝ, ∀ y, |u y| ≤ B) → ∃ w : ℝ → P.U → ℝ,
        IsHeatOn (RealTimeInterval.closed c d cd) (leviCivitaFamily P.metric) w ∧
          ∀ (t : K) (ht : (t : ℝ) ∈ Icc (c : ℝ) d) (y : P.U),
            w t y = ∫ z, u z ∂F.kernel (time s) (time t) (sc.le.trans ht.1) (slice t y)) →
    (∀ (c d e : K), c ≤ d → ∀ de : d < e, ∀ m : ProbabilityMeasure (F.Slice (time e)),
      ∃ w : ℝ → P.U → ℝ, IsConjugateHeatOn P.metric c d w ∧
        ∀ (t : K) (ht : (t : ℝ) ∈ Icc (c : ℝ) d), (∀ y, 0 ≤ w t y) ∧
          (m.toMeasure.bind (F.kernel (time t) (time e) (ht.2.trans de.le))).comap (slice t) =
            (riemannianVolumeMeasure (𝓡 4) P.U (P.metric t)).withDensity
              (fun y => ENNReal.ofReal (w t y))) →
    ∃ t : I, (t : ℝ) ∈ Ioo (-2) (-1) ∧
      F.HasLocalDimension ⟨t,A.phiInv t (j M.basepoint)⟩ 4 := by
  intro P K time slice initial terminal
  let : SigmaCompactSpace P.U :=
    isSigmaCompact_iff_sigmaCompactSpace.mp (isSigmaCompact_of_isOpen (𝓡 4) P.U.isOpen)
  obtain ⟨op,ord,flow,spacetime,metric,t,x,hit⟩ :=
    original_geometric_chart_on_pointed_soliton_collar A o a b ha hb drift inc M j embed
      localMetric potential smooth sol
  refine ⟨time t,t.2.1,?_⟩
  rw [← hit]
  exact hasLocalDimension_of_chart_kernel_evolutions F op ord (inter_subset_left.trans inc)
    P.metric flow slice spacetime metric initial terminal t x

end RicciFlow.VolumeDichotomy
