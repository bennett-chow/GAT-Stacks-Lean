/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Convergence.ScalarOnBalls
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.RescaledPointedSequence
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling

/-! # Escape of the core in smooth pointed rescalings

The fixed-point argument in Bamler–Chow–Deng–Ma–Zhang, Lemma 3.13, works for any complete
smooth pointed limit. A single point of nonzero scalar curvature detects the length scale.
-/

open Filter Set DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.CheegerGromovCompactness
universe u v w
variable {E : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] [NeZero (Module.finrank ℝ E)] {H : Type w} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]

/-- If the centers escape and the length-rescaled metrics have a complete smooth pointed
limit, their centers also escape in rescaled distance from each fixed point of nonzero
scalar curvature. For length scale `√R(xᵢ)` this gives the assertion `R(xᵢ)r(xᵢ)² → ∞`. -/
theorem MetricConvergenceData.rescaled_distance_tendsto_atTop
    (g : SmoothRiemannianMetric I M) (o : M) (ho : metricScalarAt g o ≠ 0)
    (x : ℕ → M) (a : ℕ → ℝ) (ha : ∀ i, 0 < a i) {φ : ℕ → ℕ}
    {P : PointedRiemannianManifold.{u, v, w} I}
    {F : PointedRiemannianConvergenceMaps (spatialRescaledPointedSeq g x a ha) P φ}
    (C : MetricConvergenceData F)
    (hcanonical : ∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i)
    (hc : MetricComplete P)
    (hx : Tendsto (fun i => (riemannianEDistOf g (x (φ i)) o).toReal) atTop atTop) :
    Tendsto (fun i => a (φ i) * (riemannianEDistOf g (x (φ i)) o).toReal) atTop atTop := by
  let X := spatialRescaledPointedSeq g x a ha
  let d := fun i => (riemannianEDistOf g (x (φ i)) o).toReal
  have hq : 0 < |metricScalarAt g o| := abs_pos.mpr ho
  apply tendsto_atTop.mpr
  intro r
  let b := max r 1
  obtain ⟨K, hK, hbound⟩ := C.eventually_scalar_bound_on_ball hcanonical hc (b + 1)
  let δ := Real.sqrt (|metricScalarAt g o| / K)
  have hδ : 0 < δ := Real.sqrt_pos.mpr (div_pos hq hK)
  have hδsq : δ ^ 2 = |metricScalarAt g o| / K := Real.sq_sqrt (div_pos hq hK).le
  filter_upwards [hbound, hx.eventually (eventually_gt_atTop (b / δ))]
    with i hlocal hfar
  change b / δ < d i at hfar
  change r ≤ a (φ i) * d i
  by_contra! hsmall
  have hdist : (riemannianEDistOf (X.obj (φ i)).metric (x (φ i)) o).toReal = a (φ i) * d i :=
    spatialRescaledPointedSeq_dist g x a ha (φ i) _ _
  have hball : o ∈ riemannianBallOf (X.obj (φ i)).metric (x (φ i)) (b + 1) := by
    change riemannianEDistOf (X.obj (φ i)).metric _ _ < ENNReal.ofReal _
    apply (ENNReal.lt_ofReal_iff_toReal_lt (riemannianEDistOf_ne_top (X.obj (φ i)).metric _ _)).mpr
    rw [hdist]
    linarith [le_max_left r 1]
  have hk := hlocal o hball
  change |metricScalarAt (scaleMetric (a (φ i) ^ 2) (sq_pos_of_pos (ha _)) g) o| ≤ K at hk
  rw [metricScalarAt_scaleMetric, abs_mul, abs_of_pos (inv_pos.mpr (sq_pos_of_pos (ha _))),
    ← div_eq_inv_mul] at hk
  have hsq := (div_le_iff₀ (sq_pos_of_pos (ha _))).mp hk
  have hδa : δ ≤ a (φ i) := by
    have hh : δ ^ 2 ≤ a (φ i) ^ 2 := by
      rw [hδsq, div_le_iff₀ hK]
      simpa [mul_comm] using hsq
    nlinarith [ha (φ i)]
  have hd : 0 ≤ d i := ENNReal.toReal_nonneg
  have hle := mul_le_mul_of_nonneg_right hδa hd
  have hbig := (div_lt_iff₀ hδ).mp hfar
  nlinarith [le_max_left r 1]

/-- The full spatial assertion of Bamler–Chow–Deng–Ma–Zhang, Lemma 3.13, from
subsequential smooth compactness at the scalar-curvature scale. The limit is
allowed to depend on the escaping sequence. -/
theorem scalar_mul_distance_sq_tendsto_of_rescaled_compactness
    (g : SmoothRiemannianMetric I M) (o : M) (hpos : ∀ x, 0 < metricScalarAt g x)
    (hcompact : ∀ x : ℕ → M, Tendsto (fun i => (riemannianEDistOf g (x i) o).toReal)
      atTop atTop → ∃ (φ : ℕ → ℕ) (_ : StrictMono φ)
        (P : PointedRiemannianManifold.{u, v, w} I)
        (F : PointedRiemannianConvergenceMaps
          (spatialRescaledPointedSeq g x (fun i => √(metricScalarAt g (x i)))
            (fun i => Real.sqrt_pos.mpr (hpos (x i)))) P φ) (C : MetricConvergenceData F),
        (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) ∧ MetricComplete P) :
    Tendsto (fun y => metricScalarAt g y * (riemannianEDistOf g y o).toReal ^ 2)
      (comap (fun y => (riemannianEDistOf g y o).toReal) atTop) atTop := by
  apply tendsto_of_subseq_tendsto
  intro x hx
  have hdist := tendsto_comap_iff.mp hx
  obtain ⟨φ, hφ, P, F, C, hcan, hcomplete⟩ := hcompact x hdist
  have h := C.rescaled_distance_tendsto_atTop g o (hpos o).ne' x _
    (fun i => Real.sqrt_pos.mpr (hpos _)) hcan hcomplete (hdist.comp hφ.tendsto_atTop)
  refine ⟨φ, ?_⟩
  have hs := h.atTop_mul_atTop₀ h
  apply hs.congr
  intro i
  change (√(metricScalarAt g _) * _) * (√(metricScalarAt g _) * _) = _
  rw [← sq, mul_pow, Real.sq_sqrt (hpos _).le]

end DifferentialGeometry.CheegerGromovCompactness
