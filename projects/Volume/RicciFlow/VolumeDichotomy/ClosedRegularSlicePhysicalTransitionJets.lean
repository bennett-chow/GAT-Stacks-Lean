/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedRegularSliceMetricTransitionJets
import RicciFlow.VolumeDichotomy.ClosedRegularSliceNormalizedMetricConvergence

/-! # All derivatives of the physical isometries in two fixed limiting charts

Both normalization radii depend only on the limiting metrics and the two
centers. On precompact overlaps of these balls the smooth metric limits and
pointwise convergence determine all derivatives of the actual transitions.
-/

noncomputable section
open Set Filter Metric DifferentialGeometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.TensorMetric
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N]

/-- The transition may be given on any fixed tail. An eventual physical
isometry and chart containment suffice. No bounds on its derivatives enter
as hypotheses. -/
theorem closedRegularSlice_physical_isometry_jets_in_limiting_charts
    (m : SmoothRiemannianMetric 𝓘(ℝ, E) M) (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (p : M) (q : N) :
    let A := metricChartEuclideanEquiv m p
    let B := metricChartEuclideanEquiv g q
    let c := extChartAt 𝓘(ℝ, E) p
    let b := extChartAt 𝓘(ℝ, E) q
    ∃ r > 0, ∃ s > 0, ∀ (U V : Set (EuclideanSpace ℝ (Fin (Module.finrank ℝ E)))),
      IsOpen U → IsOpen V → IsCompact (closure U) → IsCompact (closure V) →
      closure U ⊆ closedBall (A (c p)) r → closure V ⊆ closedBall (B (b q)) s →
      ∀ (m' : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) M) (g' : ℕ → SmoothRiemannianMetric 𝓘(ℝ, E) N),
      MetricCInfConvergenceOnCompacts m' m m → MetricCInfConvergenceOnCompacts g' g g →
      ∀ (φ : ℕ → M → N) (L : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →
        EuclideanSpace ℝ (Fin (Module.finrank ℝ E))),
      let Φ k := euclideanChartExpression m g (φ k) p q
      (∀ᶠ k in atTop, ∃ d : IsLocalDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (φ k),
        localPullMetric (g' k) (φ k) d = m' k ∧ MapsTo (Φ k) U V ∧
        ∀ z ∈ U, φ k (c.symm (A.symm z)) ∈ b.source) →
      (∀ z ∈ U, Tendsto (fun k => Φ k z) atTop (𝓝 (L z))) →
        MapCInfConvergenceOnCompacts U Φ L := by
  intro A B c b
  obtain ⟨r, hr, hA⟩ := closedRegularSlice_exists_normalized_metric_ball m p
  obtain ⟨s, hs, hB⟩ := closedRegularSlice_exists_normalized_metric_ball g q
  refine ⟨r, hr, s, hs, ?_⟩
  intro U V oU oV kU kV ur vs m' g' hm hg φ L Φ hrow hpoint
  let W := A.symm ⁻¹' c.target
  let Z := B.symm ⁻¹' b.target
  have uW : closure U ⊆ W := fun z hz => (hA z (ur hz)).1
  have vZ : closure V ⊆ Z := fun z hz => (hB z (vs hz)).1
  apply closedRegularSlice_transition_jets_of_metric_convergence oU oV
    ((isOpen_extChartAt_target p).preimage A.symm.continuous)
    ((isOpen_extChartAt_target q).preimage B.symm.continuous)
    kU kV uW vZ
    (fun k => closedRegularSliceNormalizedMetric m (m' k) p)
    (fun k => closedRegularSliceNormalizedMetric g (g' k) q)
    (closedRegularSliceNormalizedMetric m m p) (closedRegularSliceNormalizedMetric g g q)
    (fun k => closedRegularSlice_normalized_metric_smooth m (m' k) p)
    (fun k => closedRegularSlice_normalized_metric_smooth g (g' k) q)
    (closedRegularSlice_normalized_metric_smooth m m p)
    (closedRegularSlice_normalized_metric_smooth g g q)
    (closedRegularSlice_normalized_metric_jets m' m m hm p)
    (closedRegularSlice_normalized_metric_jets g' g g hg q)
    (fun z hz => (hA z (ur hz)).2) (fun z hz => (hB z (vs hz)).2) Φ L _ hpoint
  filter_upwards [hrow] with k hk
  obtain ⟨d, pull, maps, inSource⟩ := hk
  have back : MapsTo A.symm U c.target := fun x hx => uW (subset_closure hx)
  have smooth := B.contDiff.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (x := q)).comp
    (d.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt_symm p).comp
      A.symm.contDiff.contMDiff.contMDiffOn back)) (fun z hz => by
        change φ k (c.symm (A.symm z)) ∈ (chartAt E q).source
        simpa only [b, extChartAt_source] using inSource z hz))
  refine ⟨smooth.contDiffOn, maps, ?_, ?_⟩
  · intro z hz u v
    have hab := back hz
    have he : A (c (c.symm (A.symm z))) = z := by rw [c.right_inv hab, A.apply_symm_apply]
    have eqn := closedRegularSlice_normalized_metric_transition m (m' k) g (g' k) (φ k) d pull
      p q (c.symm (A.symm z)) (c.map_target hab) (inSource z hz) u v
    change closedRegularSliceNormalizedMetric m (m' k) p (A (c (c.symm (A.symm z)))) u v =
      closedRegularSliceNormalizedMetric g (g' k) q (Φ k z)
        (fderiv ℝ (Φ k) (A (c (c.symm (A.symm z)))) u)
        (fderiv ℝ (Φ k) (A (c (c.symm (A.symm z)))) v) at eqn
    simpa only [he] using eqn
  · intro z _ u v
    simp only [closedRegularSliceNormalizedMetric, ContinuousLinearMap.bilinearComp_apply,
      chartGramBilin_eq_innerJinv, modelInnerAt_apply]
    apply (g' k).symm

end RicciFlow.VolumeDichotomy
