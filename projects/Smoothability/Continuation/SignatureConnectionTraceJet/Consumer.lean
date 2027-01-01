import Continuation.SignatureConnectionTraceJet.All
/-! Consumers checking mixed symmetry, curvature vanishing and trace factors. -/
noncomputable section
open Bundle Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.Variation
open IndexTheory CurvatureCoordinates4
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

private def productScalar (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u v w : TangentSpace I p) (y : M) : ℝ :=
  metricHodgeStarTwoFormEndomorphism g o y
    ((LeviCivita g).alternating 2 (radialTransportAlternatingSection g p a) y
      (radialTransportSection g p w y))
    ![LeviCivita g (radialTransportSection g p u) y (radialTransportSection g p w y),
      radialTransportSection g p v y]

private def insertedLaplacian (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p)) (y : M) : ℝ :=
  ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o y
    (rawBundleConnLap g ((LeviCivita g).alternating 2)
      (radialTransportAlternatingSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y)
    ![radialTransportSection g p (b (pairLeft i)) y,
      radialTransportSection g p (b (pairRight i)) y]

-- Both mixed terms are required for symmetry in the two scalar Hessian directions.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u v w X Y : TangentSpace I p) :
    (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g)
      (productScalar g o p a u v w) p X Y =
    (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g)
      (productScalar g o p a u v w) p Y X := by
  unfold productScalar
  rw [metricHodgeStar_radialTwoFormConnectionProduct_hessian_center,
    metricHodgeStar_radialTwoFormConnectionProduct_hessian_center, add_comm]

-- In a repeated direction the two quarter-weighted mixed terms add to one half.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u v w X : TangentSpace I p) :
    (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g)
      (productScalar g o p a u v w) p X X =
    (1 / 2 : ℝ) * metricHodgeStarTwoFormEndomorphism g o p
      (riemannOp ((LeviCivita g).alternating 2) p X w a)
      ![riemannOp (LeviCivita g) p X w u, v] := by
  unfold productScalar
  rw [metricHodgeStar_radialTwoFormConnectionProduct_hessian_center]
  ring

-- Vanishing of the two actual curvature actions in one direction kills the mixed product jet.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (u v w X Y : TangentSpace I p)
    (hA : riemannOp ((LeviCivita g).alternating 2) p X w = 0)
    (hR : riemannOp (LeviCivita g) p X w = 0) :
    (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g)
      (productScalar g o p a u v w) p X Y = 0 := by
  unfold productScalar
  rw [metricHodgeStar_radialTwoFormConnectionProduct_hessian_center, hA, hR]
  simp only [_root_.zero_apply, _root_.map_zero,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, zero_add]
  rw [ContinuousAlternatingMap.map_coord_zero _ 0 rfl, mul_zero]

-- The full slot contraction vanishes when the square of the actual induced curvature does.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p)) (X Y : TangentSpace I p)
    (hA : (riemannOp ((LeviCivita g).alternating 2) p X Y).toLinearMap.comp
      (riemannOp ((LeviCivita g).alternating 2) p X Y).toLinearMap = 0) :
    -∑ i : Fin 6, ∑ j : Fin 2, metricHodgeStarTwoFormEndomorphism g o p
      (riemannOp ((LeviCivita g).alternating 2) p X Y
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]))
      (Function.update (fun j => b (![pairLeft i, pairRight i] j)) j
        (riemannOp (LeviCivita g) p X Y (b (![pairLeft i, pairRight i] j)))) = 0 := by
  rw [metricHodgeStar_twoForm_curvature_slot_trace, hA, LinearMap.comp_zero, _root_.map_zero]

-- Directional curvature vanishing kills the genuine inserted Laplacian second jet.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) (X : TangentSpace I p)
    (hR : ∀ r, riemannOp ((LeviCivita g).alternating 2) p X (b r) = 0) :
    abstractHessian g (insertedLaplacian g o p b) p X X = 0 := by
  unfold insertedLaplacian
  rw [metricHodgeStar_radialTwoFormLaplacian_trace_hessian_center g o p b hON hpos]
  simp only [hR, ContinuousLinearMap.toLinearMap_zero, LinearMap.comp_zero,
    _root_.map_zero, Finset.sum_const_zero, mul_zero]

-- Tracing the scalar Hessian keeps every ordered curvature pair and its one-half factor.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (∑ q : Fin 4, abstractHessian g (insertedLaplacian g o p b) p (b q) (b q)) =
      (1 / 2 : ℝ) * ∑ q : Fin 4, ∑ r : Fin 4,
        LinearMap.trace ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
          ((metricHodgeStarTwoFormEndomorphism g o p).toLinearMap.comp
            ((riemannOp ((LeviCivita g).alternating 2) p (b q) (b r)).toLinearMap.comp
              (riemannOp ((LeviCivita g).alternating 2) p (b q) (b r)).toLinearMap)) := by
  unfold insertedLaplacian
  simp_rw [metricHodgeStar_radialTwoFormLaplacian_trace_hessian_center g o p b hON hpos]
  exact (Finset.mul_sum ..).symm
