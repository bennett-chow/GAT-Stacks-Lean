import Continuation.SignatureUniformCenters.All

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
          ∀ t ∈ Ioc (0 : ℝ) 1, ∀ q : M,
            let L := fun ψ y => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ y -
              metricTwoFormCurvaturePotential g y (ψ y)
            let Q := fun u y => η (c, y) •
              bundleGaussianPolynomial (Module.finrank ℝ E) φ (C a) 6 u y
            let R := fun y => deriv (fun u => Q u y) t - L (Q t) y
            (twoFormMetricData g q).inner (R q) (R q) ≤ A * t ^ 8 ∧
            (twoFormMetricData g q).inner (L R q) (L R q) ≤ A * t ^ 4 ∧
            (twoFormMetricData g q).inner ((L^[2]) R q) ((L^[2]) R q) ≤ A := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨A, hA, h⟩ := exists_uniform_center_twoForm_cutoff_residual_bound g hdim
  refine ⟨A, hA, ?_⟩
  intro c
  obtain ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hφ, hC, hgerm, hQ, hbound⟩ := h c
  refine ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hφ, hC, hgerm, hQ, ?_⟩
  intro a ha t ht q
  refine ⟨?_, ?_, ?_⟩
  · simpa only [Nat.mul_zero, Nat.sub_zero, Function.iterate_zero, id_eq] using
      hbound a ha t ht q 0 (by decide)
  · simpa only [Nat.mul_one, show 8 - 4 = (4 : ℕ) from rfl, Function.iterate_one] using
      hbound a ha t ht q 1 (by decide)
  · simpa only [show 8 - 4 * 2 = (0 : ℕ) from rfl, pow_zero, mul_one] using
      hbound a ha t ht q 2 (by decide)

end IndexTheory

-- The finite-cover engine handles general compact spaces and original vector norms.
example {X F : Type*} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup F] (f : X → F) (hf : Continuous f) :
    ∃ A ≥ 0, ∀ x, ‖f x‖ ≤ A := by
  apply exists_uniform_nonneg_of_eventually_monotone (fun A x => ‖f x‖ ≤ A)
  · intro x A B hAB h
    exact h.trans hAB
  · intro x
    refine ⟨‖f x‖ + 1, by positivity, ?_⟩
    exact ((hf.norm.continuousAt (x := x)).eventually_lt_const
      (lt_add_one ‖f x‖)).mono (fun _ h => h.le)
