/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.KernelBufferExhaustion
import DifferentialGeometry.Geometry.Comparison.DistanceFamily
import DifferentialGeometry.Geometry.Metric.Distance.Finiteness

/-! # Time-dependent geometric kernel buffers

The pinned complete-metric distance-family theorem uses local metric
comparison, first exit, and compactness of the time set. We extend its
fixed-center containment to every center in a compact kernel buffer, then
combine it with compact-domain kernel continuity.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [PreconnectedSpace M]

/-- A compact spatial set has a relatively compact open distance buffer
for every metric on a compact time interval. Only continuity of the actual
metric tensors and completeness of the slices are required. -/
theorem exists_time_uniform_riemannian_buffer
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (K : Set M) (hK : IsCompact K) (O : M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ U : Set M, IsOpen U ∧ IsCompact (closure U) ∧ K ⊆ U ∧
      ∀ t ∈ Icc a b, ∀ p ∈ K, ∀ q ∉ U,
        ENNReal.ofReal R < riemannianEDistOf (I := I) (g t) p q := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hd := continuousOn_riemannianEDistOf (I := I) g ordConnected_Icc hg hcomplete O
  have hreal : ContinuousOn (fun z : ℝ × M =>
      (riemannianEDistOf (I := I) (g z.1) O z.2).toReal) (Icc a b ×ˢ K) := by
    apply ENNReal.continuousOn_toReal.comp (hd.mono (prod_mono Subset.rfl (subset_univ K)))
    intro z _
    exact riemannianEDistOf_ne_top (g z.1) O z.2
  obtain ⟨A, hA⟩ := ((isCompact_Icc.prod hK).image_of_continuousOn hreal).bddAbove
  have hnear (t : ℝ) (ht : t ∈ Icc a b) (p : M) (hp : p ∈ K) :
      riemannianEDistOf (I := I) (g t) O p ≤ ENNReal.ofReal (max A 0) := by
    rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top (g t) O p)]
    exact ENNReal.ofReal_le_ofReal ((hA ⟨(t,p), ⟨ht,hp⟩, rfl⟩).trans (le_max_left A 0))
  obtain ⟨L, hL, hballs⟩ := exists_compact_riemannianEDistOf_le_of_isCompact
    (I := I) g hg isCompact_Icc Subset.rfl hcomplete O (max A 0 + R + 1)
  obtain ⟨U, hU, hLU, hcU⟩ := exists_isOpen_superset_and_isCompact_closure (hL.union hK)
  refine ⟨U, hU, hcU, fun p hp => hLU (Or.inr hp), ?_⟩
  intro t ht p hp q hq
  by_contra hdist
  have hbound : riemannianEDistOf (I := I) (g t) O q ≤
      ENNReal.ofReal (max A 0 + R + 1) := by
    calc
      _ ≤ riemannianEDistOf (I := I) (g t) O p +
          riemannianEDistOf (I := I) (g t) p q := riemannianEDistOf_triangle (g t) O p q
      _ ≤ ENNReal.ofReal (max A 0) + ENNReal.ofReal R :=
        add_le_add (hnear t ht p hp) (le_of_not_gt hdist)
      _ = ENNReal.ofReal (max A 0 + R) := (ENNReal.ofReal_add (le_max_right A 0) hR).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  exact hq (hLU (Or.inl (hballs t ht q hbound)))

variable [MeasurableSpace M] [BorelSpace M]
/-- The uniform-in-time kernel mass and the actual time-dependent geometric
distance buffer are obtained together from compact-domain mass continuity.
No uniform spatial tightness or distance buffer is an input. -/
theorem exists_time_uniform_kernel_geometric_buffer
    (g : ℝ → SmoothRiemannianMetric I M) (a b : ℝ)
    (hg : tensor0SFamilyContinuousOnSet (I := I) (M := M) 2 (Icc a b)
      (fun t x => Tensor0SBundle.metricTensorField (I := I) (g t) x))
    (hcomplete : ∀ t ∈ Icc a b, RiemannianMetricComplete (I := I) (g t))
    (μ : ℝ → Measure M) [∀ t, IsProbabilityMeasure (μ t)]
    (K : ℕ → Set M) (hK : ∀ n, IsCompact (K n)) (hmono : Monotone K)
    (hexhaust : ⋃ n, K n = univ)
    (hcont : ∀ n, ContinuousOn (fun t => (μ t).real (K n)) (Icc a b))
    (O : M) {R ε : ℝ} (hR : 0 ≤ R) (hε : 0 < ε) :
    ∃ N : ℕ, ∃ U : Set M, IsOpen U ∧ IsCompact (closure U) ∧ K N ⊆ U ∧
      (∀ t ∈ Icc a b, (μ t).real (K N)ᶜ < ε) ∧
      ∀ t ∈ Icc a b, ∀ p ∈ K N, ∀ q ∉ U,
        ENNReal.ofReal R < riemannianEDistOf (I := I) (g t) p q := by
  obtain ⟨N, hmass⟩ := compact_exhaustion_captures_kernel_mass_uniformly μ K hK hmono
    hexhaust isCompact_Icc hcont hε
  obtain ⟨U, hU, hcU, hKU, hbuffer⟩ :=
    exists_time_uniform_riemannian_buffer g a b hg hcomplete (K N) (hK N) O hR
  exact ⟨N, U, hU, hcU, hKU, hmass, hbuffer⟩

end RicciFlow.VolumeDichotomy
