import Continuation.SignatureResidualIntegral.All

/-! Global residual bounds for bounded actual initial two-form metric energy. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

open MeasureTheory
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

example
    (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 4) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let e := fun p : M => trivializationAt E (TangentSpace I) p
    let f := fun p : M => trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) p
    ∃ A ≥ 0, ∀ c : M,
    ∃ p : M, ∃ r > 0, ∃ χ : OpenPartialHomeomorph (M × E) (M × M),
      ∃ T : M → ∀ q, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ]
          (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ),
      ∃ η : C^∞⟮I.prod I, M × M; 𝓘(ℝ), ℝ⟯,
        let Φ := fun v => expMap g c ((e p).symmL ℝ c v)
        let C := fun a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ =>
          bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
            (metricTwoFormCurvaturePotential g) Φ (fun y => (χ.symm (c, y)).2)
            (normalizedParamDensity g Φ) (T c) ((f p).continuousLinearMapAt ℝ c a)
        let φ := normalPhase c (((e p).symmL ℝ c) '' Metric.ball 0 (2 * r))
        let U := {y | (c, y) ∈ χ.target}
        IsNormalDomain I M c (((e p).symmL ℝ c) '' Metric.ball 0 (2 * r)) ∧
        η (c, c) = 1 ∧ tsupport η ⊆ χ.target ∧
        ContMDiffOn I 𝓘(ℝ, ℝ) ∞ φ U ∧
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ,
          ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
            (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
              (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y (C a n y)) U) ∧
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ n : ℕ, ∀ᶠ y in 𝓝 c,
          η (c, y) • C a n y = radialHeatCoefficientSection g c n a y) ∧
        (∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, ∀ N : ℕ, ∀ t : ℝ,
          ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
            (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
              (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y
              (η (c, y) • bundleGaussianPolynomial (Module.finrank ℝ E) φ (C a) N t y))) ∧
        ∀ a : TangentSpace I c [⋀^Fin 2]→L[ℝ] ℝ, (twoFormMetricData g c).inner a a ≤ 1 →
          ∀ t ∈ Ioc (0 : ℝ) 1, ∀ j ≤ 2,
            let L := fun ψ y => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ y -
              metricTwoFormCurvaturePotential g y (ψ y)
            let Q := fun u y => η (c, y) •
              bundleGaussianPolynomial (Module.finrank ℝ E) φ (C a) 6 u y
            let V := (L^[j]) (fun y => deriv (fun u => Q u y) t - L (Q t) y)
            ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
              (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
                (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y (V y)) ∧
            Integrable (fun y => (twoFormMetricData g y).inner (V y) (V y))
              (riemannianVolumeMeasure I M g) ∧
            (∫ y, (twoFormMetricData g y).inner (V y) (V y) ∂riemannianVolumeMeasure I M g) ≤
              A * (riemannianVolumeMeasure I M g univ).toReal * t ^ (8 - 4 * j) ∧
            Real.sqrt (∫ y, (twoFormMetricData g y).inner (V y) (V y)
              ∂riemannianVolumeMeasure I M g) ≤
              Real.sqrt (A * (riemannianVolumeMeasure I M g univ).toReal) * t ^ (4 - 2 * j) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨A, hA, h⟩ := exists_uniform_center_twoForm_cutoff_residual_integral_bound g hdim
  refine ⟨A, hA, ?_⟩
  intro c
  obtain ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hφ, hC, hgerm, hQ, hbound⟩ := h c
  refine ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hφ, hC, hgerm, hQ, ?_⟩
  intro a ha t ht j hj
  obtain ⟨hV, hi, hb, _⟩ := hbound a ha t ht j hj
  refine ⟨hV, hi, hb, ?_⟩
  apply (Real.sqrt_le_sqrt hb).trans_eq
  have hp : 8 - 4 * j = (4 - 2 * j) * 2 := by omega
  rw [hp, pow_mul, Real.sqrt_mul (mul_nonneg hA ENNReal.toReal_nonneg),
    Real.sqrt_sq (pow_nonneg ht.1.le _)]

omit [I.Boundaryless] in
-- Genuine smooth differential forms use the same original metric integral.
example (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M 2)
    (B : ℝ) (hB : ∀ x, (twoFormMetricData g x).inner (α x) (α x) ≤ B) :
    (∫ x, (twoFormMetricData g x).inner (α x) (α x) ∂riemannianVolumeMeasure I M g) ≤
      B * (riemannianVolumeMeasure I M g univ).toReal :=
  integral_twoFormMetric_self_le_of_pointwise g α.contMDiff_toFun.continuous B hB

end IndexTheory
