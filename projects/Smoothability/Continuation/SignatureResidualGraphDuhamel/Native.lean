import Continuation.SignatureResidualGraphDuhamel.Single
import Continuation.SignatureForcingNorm.NativeForcing

/-! Uniform signed graph-Duhamel control of the original order-six two-form Gaussian column. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold Smoothability
open scoped Manifold ContDiff Topology
namespace IndexTheory
open IndexTheory.Analysis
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

/-- At every center the actual order-six parametrix has a signed Duhamel correction in the
range of the square of the native shifted resolvent. Its displayed graph preimage has norm
at most the interval length times the residual constant, with the original metric volume. -/
theorem exists_uniform_center_twoForm_cutoff_graph_duhamel
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    let e := fun p : M => trivializationAt E (TangentSpace I) p
    let f := fun p : M => trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
      (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) p
    ∃ B ≥ 0, ∀ c : M,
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
          ∃ P F : ℝ → DifferentialForm I M 2,
            (∀ t y, P t y = η (c, y) •
              bundleGaussianPolynomial (Module.finrank ℝ E) φ (C a) 6 t y) ∧
            (∀ t > 0, ∀ y, F t y = deriv (fun u => P u y) t -
              (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun x => P t x) y -
                metricTwoFormCurvaturePotential g y (P t y))) ∧
            let A := Real.sqrt (B * (riemannianVolumeMeasure I M g univ).toReal)
            let j := smoothFormToAlternatingL2 g 2
            let b := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
            (∀ s ∈ Ioc (0 : ℝ) 1, ∀ k ≤ 2, ‖j ((metricHodgeLaplacianTwoForm g o ^ k) (F s))‖ ≤
              A * s ^ (4 - 2 * k)) ∧
            ∀ ε t : ℝ, 0 < ε → ε ≤ t → t ≤ 1 →
              ∃ z : (tensorL2AlternatingProjection g 2).range,
                (twoFormCurvatureShiftedResolvent g ^ 2) z =
                  twoFormHeatSemigroup g o (t - ε) (j (P ε)) - j (P t) ∧
                (twoFormCurvatureShiftedResolvent g ^ 2) z =
                  -(∫ s in ε..t, twoFormHeatSemigroup g o (t - s) (j (F s))) ∧
                ‖z‖ ≤ (A * (1 + 2 * |b| + b ^ 2)) * (t - ε) ∧
                ∃ u v : (hodgeLaplacianTwoFormL2 g).domain,
                  u.val = twoFormHeatSemigroup g o (t - ε) (j (P ε)) - j (P t) ∧
                  v.val = hodgeLaplacianTwoFormL2 g u + b • u.val ∧
                  hodgeLaplacianTwoFormL2 g v + b • v.val = z := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨B, hB, h⟩ := exists_uniform_center_twoForm_cutoff_residual_integral_bound
    g o.dimension_eq
  refine ⟨B, hB, ?_⟩
  intro c
  obtain ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hφ, hC, hgerm, hQ, hbound⟩ := h c
  refine ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hφ, hC, hgerm, hQ, ?_⟩
  intro a ha
  let e := trivializationAt E (TangentSpace I) p
  let f := trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
    (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) p
  let Φ := fun v => expMap g c (e.symmL ℝ c v)
  let C := bundleHeatCoefficientInCoordinates g ((LeviCivita g).alternating 2)
    (metricTwoFormCurvaturePotential g) Φ (fun y => (χ.symm (c, y)).2)
    (normalizedParamDensity g Φ) (T c) (f.continuousLinearMapAt ℝ c a)
  let φ := normalPhase c ((e.symmL ℝ c) '' Metric.ball 0 (2 * r))
  have hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => η (c, y)) :=
    η.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hsupport : tsupport (fun y : M => η (c, y)) ⊆ {y | (c, y) ∈ χ.target} := by
    intro y hy
    by_contra hnot
    have hnots : (c, y) ∉ tsupport η := fun hs => hnot (hsupp hs)
    have heq := (notMem_tsupport_iff_eventuallyEq.mp hnots).comp_tendsto
      ((continuous_const.prodMk continuous_id).continuousAt (x := y))
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hy
  apply cutoff_twoFormGaussian_graph_duhamel_of_pointwise_bounds g o
    (χ.open_target.preimage (continuous_const.prodMk continuous_id)) hφ hη hsupport
    C (fun k _ => hC a k) (hQ a 6) B hB
  intro s hs k hk y
  exact (hbound a ha s hs k hk).2.2.2 y

end IndexTheory
