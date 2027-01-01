import Continuation.SignatureCoordinateNaturality.All
/-! Consumers of frame naturality, true density normalization and original coefficient germs. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Integral.Measure IndexTheory
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

-- Tangent and initial-fiber coordinate changes commute at every coefficient order.
example {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)] [FiberBundle F V]
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    (K : ∀ q, V q →L[ℝ] V q) (Φ : E → M) (Ψ : M → E) (J : E → ℝ)
    (T : ∀ q, F ≃L[ℝ] V q) (a : F) (L : E ≃ₗ[ℝ] E) (A : F ≃L[ℝ] F) (n : ℕ) :
    bundleHeatCoefficientInCoordinates g cov K (Φ ∘ L) (L.symm ∘ Ψ) (J ∘ L)
      (fun q => A.trans (T q)) a n =
      bundleHeatCoefficientInCoordinates g cov K Φ Ψ J T (A a) n :=
  (bundleHeatCoefficientInCoordinates_comp_linearEquiv g cov K Φ Ψ J
    (fun q => A.trans (T q)) a L n).trans
      (bundleHeatCoefficientInCoordinates_change_initial_frame g cov K Φ Ψ J T A a n)

-- Raw density keeps the determinant factor of a nonorthonormal, possibly reversed frame.
example (g : SmoothRiemannianMetric I M) (Φ : E → M) (L : E ≃L[ℝ] E) (v : E)
    (hΦ : MDifferentiableAt 𝓘(ℝ, E) I Φ (L v)) :
    paramDensity g (Φ ∘ L) v = |L.toContinuousLinearMap.det| * paramDensity g Φ (L v) := by
  simpa only [L.fderiv] using paramDensity_comp g hΦ L.differentiableAt

variable [I.Boundaryless] [T2Space M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x

-- Every fixed invertible tangent frame has center ratio one without unit raw density.
example (g : SmoothRiemannianMetric I M) (p : M) (L : E ≃L[ℝ] E) :
    normalizedParamDensity g (expMap g p ∘ L) 0 = 1 := by
  have h := normalizedParamDensity_expMap_comp_eq_normalJacobian g p L
    (v := 0) (by simpa only [map_zero, norm_zero] using expMapC2Radius_pos g p)
  simpa only [map_zero, normalJacobian_zero] using h

-- A single center neighborhood gives all coefficients through any prescribed finite order.
example (g : SmoothRiemannianMetric I M) (p : M) (L : E ≃L[ℝ] E)
    (A : (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
    (T : ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (Ψ : M → E) (hΨ : L ∘ Ψ =ᶠ[𝓝 p] normalChartAt g p)
    (hT : ∀ᶠ q in 𝓝 p, ∀ a, T q a = radialTransportAlternatingSection g p (A a) q)
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) :
    ∀ᶠ q in 𝓝 p, ∀ j ≤ N,
      bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
        (metricTwoFormCurvaturePotential g) (expMap g p ∘ L) Ψ
        (normalizedParamDensity g (expMap g p ∘ L)) T a j q =
      radialHeatCoefficientSection g p j (A a) q := by
  induction N with
  | zero =>
    filter_upwards [bundleHeatCoefficientInCoordinates_framed_eventuallyEq_radialHeatCoefficient
      g p L A T Ψ hΨ hT a 0] with q hq
    intro j hj
    simpa only [Nat.le_zero.mp hj] using hq
  | succ N ih =>
    filter_upwards [ih,
      bundleHeatCoefficientInCoordinates_framed_eventuallyEq_radialHeatCoefficient
        g p L A T Ψ hΨ hT a (N + 1)] with q hq hh
    intro j hj
    rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · exact hh
    · exact hq j (Nat.le_of_lt_succ hj)

-- The actual connection Laplacian and potential of the framed coefficient match at the center.
example (g : SmoothRiemannianMetric I M) (p : M) (L : E ≃L[ℝ] E)
    (A : (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
    (T : ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (Ψ : M → E) (hΨ : L ∘ Ψ =ᶠ[𝓝 p] normalChartAt g p)
    (hT : ∀ᶠ q in 𝓝 p, ∀ a, T q a = radialTransportAlternatingSection g p (A a) q)
    (a : E [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) :
    let σ := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
      (metricTwoFormCurvaturePotential g) (expMap g p ∘ L) Ψ
      (normalizedParamDensity g (expMap g p ∘ L)) T a n
    rawBundleConnLap g ((LeviCivita g).alternating 2) σ p -
      metricTwoFormCurvaturePotential g p (σ p) =
      rawBundleConnLap g ((LeviCivita g).alternating 2)
        (radialHeatCoefficientSection g p n (A a)) p -
      metricTwoFormCurvaturePotential g p (radialHeatCoefficientSection g p n (A a) p) := by
  dsimp only
  have heq := bundleHeatCoefficientInCoordinates_framed_eventuallyEq_radialHeatCoefficient
    g p L A T Ψ hΨ hT a n
  obtain ⟨U, hU, hpU, -, hs⟩ := radialHeatCoefficientSection_contMDiffOn g p n
  have hΔ := rawBundleConnLap_congr_of_eventuallyEq g ((LeviCivita g).alternating 2)
    inferInstance (((hs (A a)).contMDiffAt (hU.mem_nhds hpU)).of_le (by simp))
    (heq.mono fun q hq => hq.symm)
  rw [hΔ.symm, heq.self_of_nhds]
