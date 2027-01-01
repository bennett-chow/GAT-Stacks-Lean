/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.CompactManifoldLimits
import DifferentialGeometry.Geometry.Compactness.CheegerGromov.Pointed.Convergence.FixedDomain
import DifferentialGeometry.Geometry.Metric.Convergence.Restriction
import DifferentialGeometry.Geometry.Metric.Convergence.Naturality.PullbackCrossConvergence

/-! # Smooth global convergence on an entire compact marked manifold -/
noncomputable section
open Set Filter Manifold
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.CheegerGromovCompactness
open PDE.RicciFlow.Perelman.KappaSolutions
universe u a b
variable {E : Type a} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
    {H : Type b} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology PointedRiemannianManifold.charted
  PointedRiemannianManifold.smooth PointedRiemannianManifold.t2
  PointedRiemannianManifold.sigmaCompact
variable {X : PointedRiemannianSeq.{u, a, b} (I := I)}

/-- On all sufficiently late members the comparison gauges are genuine global
diffeomorphisms. Their pullback metrics converge to the single canonical limit in
all orders, on every compact set including the entire compact limit. -/
theorem MetricCompactLimit.exists_global_metric_convergence (D : MetricCompactLimit X)
    (hcan : ∀ k, D.convergence.metrics.domain k =
      CanonicalMetricCompactness.canonicalSourceData D.maps k) [ConnectedSpace D.limit.M]
    [∀ i, CompactSpace (X.obj i).M] {R : ℝ} (hR : 0 ≤ R)
    (hd : ∀ᶠ i in atTop, ∀ x, riemannianEDistOf (X.obj i).metric (X.obj i).basepoint x ≤
      ENNReal.ofReal R) :
    ∃ n : ℕ, ∃ Φ : ∀ i, D.limit.M ≃ₘ⟮I,I⟯ (X.obj (D.subseq (i+n))).M,
      (∀ i x, Φ i x = D.maps.map (i+n) x) ∧
      MetricCInfConvergenceOnCompacts (fun i => Diffeomorph.pullbackMetricCross
        (X.obj (D.subseq (i+n))).metric (Φ i)) D.limit.metric D.limit.metric := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨n,hn⟩ := eventually_atTop.mp (D.eventually_global_of_bounded_radius hcan hR hd)
  have hall (i : ℕ) := hn (i+n) (Nat.le_add_left _ _)
  let Φ i := globalDiffeomorphOfUniv (D.maps.partialDiffeomorph (i+n)) (hall i).1 (hall i).2
  let G i := Diffeomorph.pullbackMetricCross (X.obj (D.subseq (i+n))).metric (Φ i)
  let U : TopologicalSpace.Opens D.limit.M := ⊤
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have hU (i : ℕ) : (U : Set D.limit.M) ⊆ (D.maps.partialDiffeomorph (i+n)).source :=
    (hall i).1 ▸ subset_univ _
  have hh := metricCInfConvergenceOnCompacts_of_pointed_pullback D.maps D.convergence.metrics
    hcan U n hU (fun i => (G i).restrictOpen U) (fun i x v w => by
      rw [SmoothRiemannianMetric.restrictOpen_inner]
      exact Diffeomorph.pullbackMetricCross_inner _ (Φ i) _ _ _)
  refine ⟨n,Φ,fun _ _ => rfl,?_⟩
  let f : D.limit.M → U := fun x => ⟨x,mem_univ _⟩
  have hf : Continuous f := continuous_id.subtype_mk _
  intro K hK p ε hε
  obtain ⟨N,hN⟩ := hh (f '' K) (hK.image hf) p ε hε
  refine ⟨N,fun i hi => ?_⟩
  have h := hN i hi
  rw [metricDerivNormSupOn_restrictOpen,Set.image_image] at h
  have hid : (fun x => ((f x : U) : D.limit.M)) '' K = K := image_id K
  rw [hid] at h
  exact h

end DifferentialGeometry.CheegerGromovCompactness
