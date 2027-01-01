import Continuation.SignatureCurvatureTrace.All
/-! Consumers of the actual operators, heat signs, trace weights and source germs. -/
noncomputable section
open scoped Manifold ContDiff Topology BigOperators Matrix Matrix.Norms.Frobenius
open Manifold Bundle DifferentialGeometry ContinuousAlternatingMap IndexTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open CurvatureCoordinates4 MetricCurvature4
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

-- Matrix kernels are exactly the kernels of the actual geometric potential.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (a : TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    metricTwoFormCurvaturePotential g x a = 0 ↔
      negativeWeitzenbockMatrix (coefficients g x b) *ᵥ twoFormCoordinates a b = 0 := by
  have h := negative_twoFormCurvaturePotential_coordinates g x b hON a
  constructor
  · intro ha
    rw [ha, neg_zero] at h
    exact h.symm
  · intro ha
    apply neg_eq_zero.mp
    apply (twoFormCoordinatesEquiv b).injective
    change twoFormCoordinates (-(metricTwoFormCurvaturePotential g x a)) b = _
    rw [h, ha]
    rfl

-- The full coordinate identity controls composition, not only an individual diagonal entry.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (a : TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ) :
    let A := -(metricTwoFormCurvaturePotential g x).toLinearMap
    twoFormCoordinates (A (A a)) b =
      (negativeWeitzenbockMatrix (coefficients g x b) *
        negativeWeitzenbockMatrix (coefficients g x b)) *ᵥ twoFormCoordinates a b := by
  change twoFormCoordinates (-(metricTwoFormCurvaturePotential g x
    (-(metricTwoFormCurvaturePotential g x a)))) b = _
  rw [negative_twoFormCurvaturePotential_coordinates g x b hON,
    negative_twoFormCurvaturePotential_coordinates g x b hON, Matrix.mulVec_mulVec]

-- Vanishing of the coordinate matrix forces the original induced curvature operator to vanish.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0) (i j : Fin 4)
    (hR : curvatureTwoFormMatrix (coefficients g x b) i j = 0) :
    riemannOp ((LeviCivita g).alternating 2) x (b i) (b j) = 0 := by
  apply ContinuousLinearMap.ext
  intro a
  apply (twoFormCoordinatesEquiv b).injective
  change twoFormCoordinates (riemannOp ((LeviCivita g).alternating 2) x (b i) (b j) a) b = _
  rw [riemannOp_alternating_coordinates g x b hON, hR, Matrix.zero_mulVec]
  rfl

-- Every scalar multiple of the actual inserted positive-potential trace vanishes.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) (c : ℝ) :
    LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
      (c • ((metricHodgeStarTwoFormEndomorphism g o x).toLinearMap.comp
        (metricTwoFormCurvaturePotential g x).toLinearMap)) = 0 := by
  rw [map_smul, trace_metricHodgeStar_twoFormCurvaturePotential, smul_zero]

private def potentialSquareTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M) : ℝ :=
    let A := -(metricTwoFormCurvaturePotential g x).toLinearMap
    let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap
    let P := (exteriorPower.musicalEquiv 2).toLinearEquiv.symm.conj A
    LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace 𝓘(ℝ, Euclidean4) x))
        (S.comp (P.comp P))

private def connectionSquareTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x)) : ℝ :=
    let A := fun i j : Fin 4 => (riemannOp (I := 𝓘(ℝ, Euclidean4))
      ((LeviCivita (I := 𝓘(ℝ, Euclidean4)) g).alternating 2) x (b i) (b j)).toLinearMap
    let : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
    let : InnerProductSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
      (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
    let S := (exteriorPower.hodgeStar (k := 2) (l := 2) (tangentFlatLinear g x)
      (tangentFlatEquiv g x).bijective (metricExteriorVolume g o x)
      o.dimension_eq.symm).toLinearMap
    let K := fun i j : Fin 4 => (exteriorPower.musicalEquiv 2).toLinearEquiv.symm.conj (A i j)
    (∑ i : Fin 4, ∑ j : Fin 4,
      LinearMap.trace ℝ (⋀[ℝ]^2 (TangentSpace 𝓘(ℝ, Euclidean4) x))
        (S.comp ((K i j).comp (K i j))))

-- The two geometric heat contributions have the required combined factor four thirds.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x))
    (hON : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation x) :
    (1 / 2 : ℝ) * potentialSquareTrace g o x +
      (1 / 12 : ℝ) * connectionSquareTrace g o x b =
      (4 / 3 : ℝ) * (‖selfDualWeylBlock (coefficients g x b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g x b)‖ ^ 2) := by
  have hP : potentialSquareTrace g o x =
      4 * (‖selfDualWeylBlock (coefficients g x b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g x b)‖ ^ 2) :=
    trace_hodgeStar_negative_twoFormCurvaturePotential_sq g o x b hON hpos
  have hC : connectionSquareTrace g o x b =
      -8 * (‖selfDualWeylBlock (coefficients g x b)‖ ^ 2 -
        ‖antiSelfDualWeylBlock (coefficients g x b)‖ ^ 2) :=
    sum_trace_hodgeStar_riemannOp_alternating_sq_eq_weyl_norm g o x b hON hpos
  rw [hP, hC]
  ring

-- Radial trace vanishing uses any basis, without orthonormality or positive orientation of it.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p y : M)
    (hy : y ∈ radialTransportSectionDomain g p)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p)) (c : ℝ) :
    ∑ i : Fin 6, c * metricHodgeStarTwoFormEndomorphism g o y
      (metricTwoFormCurvaturePotential g y
        (radialTransportAlternatingSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) y))
      ![radialTransportSection g p (b (pairLeft i)) y,
        radialTransportSection g p (b (pairRight i)) y] = 0 := by
  rw [← Finset.mul_sum,
    metricHodgeStar_radialTwoForm_curvaturePotential_trace_eq_zero g o p y hy b, mul_zero]

-- Germ equality permits differentiating the actual weighted source trace.
example
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    fderiv ℝ (fun v : Euclidean4 => ∑ i : Fin 6,
      metricHodgeStarTwoFormEndomorphism g o p
        (Real.sqrt (normalJacobian g p v) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialHeatLeadingSection g p
                (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) (expMap g p v) -
            metricTwoFormCurvaturePotential g (expMap g p v)
              (radialHeatLeadingSection g p
                (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])
                  (expMap g p v))).compContinuousLinearMap
                  (radialTransportLinearMapAt g p (expMap g p v)).toContinuousLinearMap)
        ![b (pairLeft i), b (pairRight i)]) 0 =
      fderiv ℝ (fun v : Euclidean4 => ∑ i : Fin 6,
        metricHodgeStarTwoFormEndomorphism g o (expMap g p v)
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (radialTransportAlternatingSection g p
              (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) (expMap g p v))
          ![radialTransportSection g p (b (pairLeft i)) (expMap g p v),
            radialTransportSection g p (b (pairRight i)) (expMap g p v)]) 0 := by
  exact (radialHeatLeadingSection_weighted_source_hodgeStar_trace g o p b hON hpos).fderiv_eq
