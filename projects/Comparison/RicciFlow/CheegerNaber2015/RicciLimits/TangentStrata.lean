/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Geometry.Metric.PointedLimitIsometry
import RicciFlow.CheegerNaber2015.Stratification.Symmetry
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.TangentExistence
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.TangentRealization

/-! Realization of a split tangent occurring in (2.5) by the original Riemannian manifolds.
The based point in the resulting split model is retained throughout the realization. -/

noncomputable section

open Set Filter Metric Manifold
open scoped ENNReal Topology ContDiff Manifold

universe u

namespace Metric

/-- A symmetric tangent in Definition 2.4 may be realized directly on a compact-link
product cone. The point provided by the isometry is a genuine based limit point. -/
theorem notMem_singularStratum_iff_tangent_splitCone {X : Type u} [MetricSpace X] (k : ℕ)
    (x : X) : x ∉ singularStratum k X ↔
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z) (q : SplitCone (k + 1) Z),
      IsTangentCone x q := by
  classical
  change (¬ ¬ _) ↔ _
  rw [not_not]
  constructor
  · rintro ⟨Y, mY, y, ⟨r, hr, hzero, hlim⟩, Z, mZ, cZ, ⟨e⟩⟩
    exact ⟨Z, mZ, cZ, e y, r, hr, hzero,
      @TendstoPointedGromovHausdorff.map_target_isometryEquiv (fun _ => X)
        (fun i => (inferInstance : PseudoMetricSpace X).rescale (r i)⁻¹ (inv_pos.mpr (hr i)))
        (fun _ => x) _ _ _ _ _ hlim e⟩
  · rintro ⟨Z, mZ, cZ, q, h⟩
    exact ⟨_, inferInstance, q, h, isKSymmetric_splitCone (k + 1) Z⟩

end Metric

namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison

open Curvature Tensor0SBundle Integral.Measure

variable {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A point outside a classical stratum has a split cone limit of the *same* smooth source
manifolds after recentering, passing to a subsequence and rescaling. The tensors on this
sequence tend uniformly to zero and the rescaled unit balls are uniformly noncollapsed. -/
theorem exists_noncollapsed_split_blowup_of_notMem_singularStratum
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle I (M i))]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (o : ∀ i, M i) {v : ℝ} (hv : 0 < v)
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ))
    (hvol : ∀ i, ENNReal.ofReal v ≤
      riemannianVolumeMeasure I (M i) (g i) (riemannianBallOf (g i) (o i) 1))
    {X : Type u} [MetricSpace X] (p x : X)
    (hlim :
      let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
      let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      TendstoPointedGromovHausdorff M o p)
    (k : ℕ) (hx : x ∉ singularStratum k X) :
    let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
    ∃ (Z : Type u) (_ : MetricSpace Z) (_ : CompactSpace Z) (q : SplitCone (k + 1) Z)
      (r : ℕ → ℝ) (hr : ∀ i, 0 < r i), Tendsto r atTop (𝓝 0) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ y : ∀ i, M (φ i),
        let G := fun i => scaleMetric ((r i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (hr i))) (g (φ i))
        (∀ i, (riemannianEDistOf (g (φ i)) (y i) (o (φ i))).toReal ≤ dist x p + 2) ∧
        (∀ i, RiemannianMetricComplete (G i)) ∧
        (let : ∀ i, PseudoMetricSpace (M (φ i)) := fun i => (G i).toPseudoMetricSpace
         TendstoPointedGromovHausdorff (fun i => M (φ i)) y q) ∧
        (∀ i z, Real.sqrt (normSq0S (G i) z 2 (metricRicciAt (G i) z)) ≤
          ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r i ^ 2) ∧
        Tendsto (fun i => ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r i ^ 2) atTop (𝓝 0) ∧
        ∃ κ > 0, ∀ i, ENNReal.ofReal κ ≤
          riemannianVolumeMeasure I (M (φ i)) (G i) (riemannianBallOf (G i) (y i) 1) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
  obtain ⟨Z, mZ, cZ, q, r, hr, hzero, ht⟩ :=
    (notMem_singularStratum_iff_tangent_splitCone k x).mp hx
  exact ⟨Z, mZ, cZ, q, r, hr, hzero,
    exists_noncollapsed_riemannian_tangent_realization M g hg o hv hRic hvol p x q
      hlim r hr hzero ht⟩

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
