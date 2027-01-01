import Continuation.SignatureFirstCoefficient.All
/-! Consumers checking finite regularity, radial integration, signs and genuine trace germs. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Exponential
open IndexTheory CurvatureCoordinates4
open scoped Manifold ContDiff Topology BigOperators

-- An arbitrary change away from the center leaves the derivative of its radial integral unchanged.
example {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (k : ℕ) (f h : E → F)
    {r : ℝ} (hr : 0 < r) (heq : ∀ x ∈ Metric.ball (0 : E) r, f x = h x) :
    fderiv ℝ (radialIntegral k f) 0 = fderiv ℝ (radialIntegral k h) 0 := by
  apply (radialIntegral_eventuallyEq k ?_).fderiv_eq
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  exact heq x hx

-- A linear measurement of the actual integral equals the same weighted integral of measurements.
example {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    (L : F →L[ℝ] G) (k : ℕ) {f : E → F} {r : ℝ}
    (hr : 0 < r) (hf : ContinuousOn f (Metric.ball 0 r)) {x : E} (hx : ‖x‖ < r) :
    L (radialIntegral k f x) = radialIntegral k (fun y => L (f y)) x :=
  map_radialIntegral L k ((convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr)) hf
    (by simpa using hx)

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance (k : ℕ) : FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := k) (Module.finBasis ℝ E)).finiteDimensional_of_finite

-- One neighborhood preserves C1 input regularity in every degree, including degree zero.
example (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∀ (k : ℕ)
      (a : M → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) (V : Set M),
      ContMDiffOn I 𝓘(ℝ, TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ) 1 a V →
      ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) 1
        (fun y => (⟨y, radialTransportAlternatingSection g p (a y) y⟩ :
          TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
            (fun y : M => TangentSpace I y [⋀^Fin k]→L[ℝ] ℝ))) (U ∩ V) := by
  obtain ⟨U, hU, hpU, -, hs⟩ := radialTransportAlternatingSection_contMDiffOn_variable g p
  exact ⟨U, hU, hpU, fun k a V ha => hs k a V 1 ha⟩

-- The constructed coefficient is the negative actual Laplace-type source at its center.
example (g : SmoothRiemannianMetric I M) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    radialHeatFirstSection g p a p =
      -(-rawBundleConnLap g ((LeviCivita g).alternating 2)
          (radialHeatLeadingSection g p a) p +
        metricTwoFormCurvaturePotential g p (radialHeatLeadingSection g p a p)) := by
  rw [radialHeatFirstSection_center, twoFormLaplacian_radialHeatLeadingSection_center]
  abel

-- One open neighborhood provides actual C2 germs for all initial two-forms at every point of it.
example (g : SmoothRiemannianMetric I M) (p : M) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (y : M), y ∈ U →
        ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) 2
          (fun z => (⟨z, radialHeatFirstSection g p a z⟩ :
            TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun z : M => TangentSpace I z [⋀^Fin 2]→L[ℝ] ℝ))) y := by
  obtain ⟨U, hU, hpU, -, hs⟩ := radialHeatFirstSection_contMDiffOn g p
  exact ⟨U, hU, hpU, fun a y hy => ((hs a).contMDiffAt (hU.mem_nhds hy)).of_le (by simp)⟩
end General

section Four
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) :=
  (elementaryCovectorBasis (k := 2) (Module.finBasis ℝ Euclidean4)).finiteDimensional_of_finite

-- Scalar weighting preserves the zero center trace of the constructed first coefficient.
example (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) (c : ℝ) :
    ∑ i : Fin 6, c * metricHodgeStarTwoFormEndomorphism g o p
      (radialHeatFirstSection g p
        (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) p)
      ![b (pairLeft i), b (pairRight i)] = 0 := by
  rw [← Finset.mul_sum, radialHeatFirstSection_hodgeStar_trace_center g o p b hON hpos,
    mul_zero]

-- The integral trace formula holds on a germ and can therefore be differentiated.
example
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (p : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace 𝓘(ℝ, Euclidean4) p))
    (hON : ∀ i j, g.inner p (b i) (b j) = if i = j then 1 else 0)
    (hpos : b.orientation = o.orientation p) :
    fderiv ℝ (fun v : Euclidean4 => ∑ i : Fin 6,
      metricHodgeStarTwoFormEndomorphism g o (expMap g p v)
        (radialHeatFirstSection g p
          (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i]) (expMap g p v))
        ![radialTransportSection g p (b (pairLeft i)) (expMap g p v),
          radialTransportSection g p (b (pairRight i)) (expMap g p v)]) 0 =
      fderiv ℝ (fun v : Euclidean4 => (Real.sqrt (normalJacobian g p v))⁻¹ *
        radialIntegral 0 (fun w : Euclidean4 => ∑ i : Fin 6,
          metricHodgeStarTwoFormEndomorphism g o (expMap g p w)
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (radialTransportAlternatingSection g p
                (elementaryCovector b.cDualBasis ![pairLeft i, pairRight i])) (expMap g p w))
            ![radialTransportSection g p (b (pairLeft i)) (expMap g p w),
              radialTransportSection g p (b (pairRight i)) (expMap g p w)]) v) 0 := by
  exact (radialHeatFirstSection_hodgeStar_trace_radialIntegral g o p b hON hpos).fderiv_eq

end Four
