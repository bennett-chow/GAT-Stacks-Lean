import Continuation.SignatureLeadingTrace.All
/-! Consumers checking eigenform transport, trace cancellations and a uniform source radius. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry ContinuousAlternatingMap IndexTheory
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open CurvatureCoordinates4
open scoped Manifold ContDiff Topology BigOperators
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (x : M) : FiniteDimensional ℝ (TangentSpace I x) :=
  inferInstanceAs (FiniteDimensional ℝ E)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ E)).finiteDimensional_of_finite

-- Pullback preserves actual Hodge eigenspaces, including the positive and negative eigenspaces.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (a : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) (c : ℝ)
    (ha : metricHodgeStarTwoFormEndomorphism g o y a = c • a) :
    metricHodgeStarTwoFormEndomorphism g o p
        (a.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap) =
      c • a.compContinuousLinearMap (radialTransportLinearMapAt g p y).toContinuousLinearMap := by
  rw [← metricHodgeStarTwoFormEndomorphism_radial_pullback g o p y hy, ha]
  rfl

-- Every scalar weighting of the order-zero trace still vanishes on the entire radial domain.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) (c : ℝ) :
    ∑ i : Fin 6, c * metricHodgeStarTwoFormEndomorphism g o y
      (radialTransportAlternatingSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) y)
      ![radialTransportSection g p (b (pairLeft i)) y,
        radialTransportSection g p (b (pairRight i)) y] = 0 := by
  rw [← Finset.mul_sum, metricHodgeStar_radialTwoForm_trace_eq_zero g o p y hy b hON hpos,
    mul_zero]

-- One neighborhood gives first-order cancellation in every tangent direction.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ y ∈ U, ∀ (X : TangentSpace I y) (c : ℝ),
      ∑ i : Fin 6, c * metricHodgeStarTwoFormEndomorphism g o y
        ((LeviCivita g).alternating 2
          (radialTransportAlternatingSection g p
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) y X)
        ![radialTransportSection g p (b (pairLeft i)) y,
          radialTransportSection g p (b (pairRight i)) y] = 0 := by
  obtain ⟨U, hU, hpU, -, hs⟩ :=
    metricHodgeStar_radialTwoFormConnection_trace_eq_zero g o p b hON hpos
  refine ⟨U, hU, hpU, fun y hy X c => ?_⟩
  rw [← Finset.mul_sum, hs y hy X, mul_zero]

-- At the center the actual weighted and unweighted inserted Hessian traces agree.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) (X Y : TangentSpace I p) :
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
        (((LeviCivita g).alternating 2).hessian (LeviCivita g)
          (radialHeatLeadingSection g p
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) p X Y)
        ![b (pairLeft i), b (pairRight i)]) =
      ∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
        (((LeviCivita g).alternating 2).hessian (LeviCivita g)
          (radialTransportAlternatingSection g p
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) p X Y)
        ![b (pairLeft i), b (pairRight i)] := by
  obtain ⟨U, -, hpU, -, h⟩ := radialHeatLeadingSection_hodgeStar_hessian_trace g o p b hON hpos
  simpa only [radialTransportSection_center, normalChartAt_centre,
    normalJacobian_inv_sqrt_zero, one_mul] using h p hpU X Y

-- The same cancellation survives the actual full Laplacian trace at the center.
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    (∑ i : Fin 6, metricHodgeStarTwoFormEndomorphism g o p
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatLeadingSection g p
            (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) p)
        ![b (pairLeft i), b (pairRight i)]) = 0 := by
  obtain ⟨U, -, hpU, -, h⟩ := radialHeatLeadingSection_hodgeStar_laplacian_trace g o p b hON hpos
  have hh := h p hpU
  simpa only [rawBundleConnLap_radialAlternatingSection_center_zero, _root_.map_zero,
    ContinuousAlternatingMap.coe_zero, Pi.zero_apply, Finset.sum_const_zero, mul_zero,
    radialTransportSection_center] using hh

-- A single positive radius supplies actual C-infinity germs for every initial two-form.
example (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ r : ℝ, 0 < r ∧ r ≤ expMapC2Radius g p ∧
      ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (v : E), ‖v‖ < r →
        ContDiffAt ℝ ∞ (fun w : E =>
          Real.sqrt (normalJacobian g p w) •
            (show TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ from
              (rawBundleConnLap g ((LeviCivita g).alternating 2)
                  (radialHeatLeadingSection g p a) (expMap g p w) -
                metricTwoFormCurvaturePotential g (expMap g p w)
                  (radialHeatLeadingSection g p a (expMap g p w))).compContinuousLinearMap
                (radialTransportLinearMapAt g p (expMap g p w)).toContinuousLinearMap)) v := by
  obtain ⟨r, hr, hle, hs⟩ := radialHeatLeadingSection_weighted_source_contDiffOn g p
  refine ⟨r, hr, hle, fun a v hv => ?_⟩
  exact (hs a).contDiffAt (Metric.isOpen_ball.mem_nhds (by simpa using hv))
