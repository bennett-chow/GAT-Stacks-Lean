import Continuation.SignatureIntrinsicDensity.All
/-! Consumers checking intrinsic basis independence, signs and compact bounds. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open IndexTheory CurvatureCoordinates4 MetricCurvature4 ContinuousAlternatingMap
open scoped Manifold ContDiff BigOperators Matrix.Norms.Frobenius
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedSpace x

-- Normalized actual second coefficients computed in two positive orthonormal bases agree.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b c : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hb : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, g.inner p (c i) (c j) = if i = j then 1 else 0)
    (hbo : b.orientation = o.orientation p) (hco : c.orientation = o.orientation p) :
    (1 / (4 * Real.pi) ^ 2) * (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (radialHeatSecondSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      ![b (pairLeft i), b (pairRight i)]) =
    (1 / (4 * Real.pi) ^ 2) * (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (radialHeatSecondSection g p
        (elementaryCovector c.cDualBasis ![pairLeft i, pairRight i]) p)
      ![c (pairLeft i), c (pairRight i)]) := by
  rw [radialHeatSecondSection_hodgeStar_trace_eq_metricSignatureDensity4 g o p b hb hbo,
    radialHeatSecondSection_hodgeStar_trace_eq_metricSignatureDensity4 g o p c hc hco]

-- The squared Weyl-block norm difference is independent of the positive orthonormal basis.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b c : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hb : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hc : ∀ i j, g.inner p (c i) (c j) = if i = j then 1 else 0)
    (hbo : b.orientation = o.orientation p) (hco : c.orientation = o.orientation p) :
    ‖selfDualWeylBlock (coefficients g p b)‖ ^ 2 -
      ‖antiSelfDualWeylBlock (coefficients g p b)‖ ^ 2 =
    ‖selfDualWeylBlock (coefficients g p c)‖ ^ 2 -
      ‖antiSelfDualWeylBlock (coefficients g p c)‖ ^ 2 := by
  have h := (metricSignatureDensity4_eq_weyl_norm g o p b hb hbo).symm.trans
    (metricSignatureDensity4_eq_weyl_norm g o p c hc hco)
  exact mul_left_cancel₀ (by positivity : (1 / (12 * Real.pi ^ 2) : ℝ) ≠ 0) h

-- Absolute density is unchanged when the actual orientation is reversed.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M) :
    |metricSignatureDensity4 g o.opposite p| = |metricSignatureDensity4 g o p| := by
  rw [metricSignatureDensity4_opposite, abs_neg]

-- Balanced original Weyl-block norms imply zero intrinsic density.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hb : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hbo : b.orientation = o.orientation p)
    (hW : ‖selfDualWeylBlock (coefficients g p b)‖ =
      ‖antiSelfDualWeylBlock (coefficients g p b)‖) : metricSignatureDensity4 g o p = 0 := by
  rw [metricSignatureDensity4_eq_weyl_norm g o p b hb hbo, hW, sub_self, mul_zero]

-- On a compact manifold, one bound controls the actual normalized coefficient in every frame.
example [CompactSpace M] (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) :
    ∃ C : ℝ, ∀ (p : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)),
      (∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0) →
      b.orientation = o.orientation p →
      |(1 / (4 * Real.pi) ^ 2) * (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
        (radialHeatSecondSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
        ![b (pairLeft i), b (pairRight i)])| ≤ C := by
  have h := isCompact_univ.image (metricSignatureDensity4_contMDiff g o).continuous.abs
  obtain ⟨C, hC⟩ := h.bddAbove
  refine ⟨C, fun p b hb hbo => ?_⟩
  rw [radialHeatSecondSection_hodgeStar_trace_eq_metricSignatureDensity4 g o p b hb hbo]
  exact hC ⟨p, mem_univ p, rfl⟩
