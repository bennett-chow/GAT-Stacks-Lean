import Continuation.SignatureSecondCoefficient.All
/-! Consumers of actual second transport, regularity, orientation and normalization. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory CurvatureCoordinates4 MetricCurvature4
open scoped Manifold ContDiff Topology BigOperators Matrix.Norms.Frobenius

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

-- The weighted pullback radius also works for degree zero and all inputs on the supplied domain.
example (g : SmoothRiemannianMetric I M) (p : M) {V : Set M}
    (hV : IsOpen V) (hpV : p ∈ V) :
    ∃ r : ℝ, 0 < r ∧ ∀ (σ : ∀ y : M, TangentSpace I y [⋀^Fin 0]→L[ℝ] ℝ),
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 0]→L[ℝ] ℝ)) ∞
        (fun y => (⟨y, σ y⟩ : TotalSpace (E [⋀^Fin 0]→L[ℝ] ℝ)
          (fun y : M => TangentSpace I y [⋀^Fin 0]→L[ℝ] ℝ))) V →
      ContDiffOn ℝ ∞ (fun v : E => Real.sqrt (normalJacobian g p v) •
        (σ (expMap g p v)).compContinuousLinearMap
          (radialTransportLinearMapAt g p (expMap g p v)).toContinuousLinearMap)
        (Metric.ball 0 r) := by
  obtain ⟨r, hr, -, h⟩ := radialTransportAlternatingPullback_weighted_contDiffOn g p hV hpV
  exact ⟨r, hr, h 0⟩

-- Every initial two-form has a C2 germ at every point of one common open neighborhood.
example (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (y : M), y ∈ U →
        ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
          (fun z => (⟨z, radialHeatSecondSection g p a z⟩ :
            TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y := by
  obtain ⟨U, hU, hpU, -, hs⟩ := radialHeatSecondSection_contMDiffOn g p
  exact ⟨U, hU, hpU, fun a y hy => ((hs a).contMDiffAt (hU.mem_nhds hy)).of_le (by simp)⟩

-- The actual coefficient is minus one half of the original Laplace-type operator at the center.
example (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    (2 : ℝ) • radialHeatSecondSection g p a p =
      -(-rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatFirstSection g p a) p +
        metricTwoFormCurvaturePotential g p (radialHeatFirstSection g p a p)) := by
  rw [radialHeatSecondSection_center, smul_smul]
  norm_num
  abel

-- A zero actual covariant Hessian gives a zero scalar Hessian in the genuine radial test frame.
example (g : SmoothRiemannianMetric I M) (p : M)
    {a : ∀ y : M, TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ}
    (ha : ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
      (fun y => (⟨y, a y⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y : M => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) p)
    (u v X : TangentSpace I p)
    (hH : ((LeviCivita g).alternating 2).hessian (LeviCivita g) a p X X = 0) :
    abstractHessian g (fun y => a y
      ![radialTransportSection g p u y, radialTransportSection g p v y]) p X X = 0 := by
  rw [← alternating_hessian_apply_radial_center g p ha, hH]
  rfl
end General

section Four
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

-- Directional vanishing of the actual induced curvature kills the first coefficient trace Hessian.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) (X : TangentSpace 𝓘(ℝ, Euclidean4) p)
    (hR : ∀ r, riemannOp ((LeviCivita g).alternating 2) p X (b r) = 0) :
    abstractHessian g (fun y => ∑ i : Fin 6,
      metricHodgeStarTwoFormEndomorphism g o y
        (radialHeatFirstSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) y)
        ![radialTransportSection g p (b (pairLeft i)) y,
          radialTransportSection g p (b (pairRight i)) y]) p X X = 0 := by
  rw [radialHeatFirstSection_hodgeStar_trace_hessian_center g o p b hON hpos]
  simp only [hR, ContinuousLinearMap.toLinearMap_zero, LinearMap.comp_zero,
    _root_.map_zero, Finset.sum_const_zero, mul_zero]

-- Equal Weyl-block norms force the actual second coefficient's inserted trace to vanish.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p)
    (hW : ‖selfDualWeylBlock (coefficients g p b)‖ =
      ‖antiSelfDualWeylBlock (coefficients g p b)‖) :
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (radialHeatSecondSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      ![b (pairLeft i), b (pairRight i)]) = 0 := by
  rw [radialHeatSecondSection_hodgeStar_trace_eq_weyl_norm g o p b hON hpos,
    hW, sub_self, mul_zero]

-- With vanishing anti-self-dual block, the actual normalized coefficient is nonnegative.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) (hW : antiSelfDualWeylBlock (coefficients g p b) = 0) :
    0 ≤ (1 / (4 * Real.pi) ^ 2) *
      (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
        (radialHeatSecondSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
        ![b (pairLeft i), b (pairRight i)]) := by
  rw [radialHeatSecondSection_hodgeStar_trace_gaussian_normalization g o p b hON hpos,
    hW, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero]
  positivity

-- Reversing the actual orientation reverses the inserted trace in any supplied tangent basis.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) :
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o.opposite p
      (radialHeatSecondSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      ![b (pairLeft i), b (pairRight i)]) =
    -(∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
      (radialHeatSecondSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      ![b (pairLeft i), b (pairRight i)]) := by
  rw [metricHodgeStarTwoFormEndomorphism_opposite]
  change (∑ i : Fin 6, -(metricHodgeStarTwoFormEndomorphism g o p
    (radialHeatSecondSection g p
      (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
    ![b (pairLeft i), b (pairRight i)])) = _
  rw [Finset.sum_neg_distrib]
end Four
