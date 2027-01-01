import Continuation.SignatureForcingNorm.All

/-! Global residual bounds for bounded actual initial two-form metric energy. -/
noncomputable section
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature TauCeti.Manifold Smoothability
open DifferentialGeometry.Tensor0SBundle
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

/- The same residual supplies both Duhamel forcing bounds with one constant. -/
example
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (b : ℝ) :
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
          ∃ F : Ioi (0 : ℝ) → DifferentialForm I M 2,
            (∀ t : Ioi (0 : ℝ), ∀ y,
              let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
                metricTwoFormCurvaturePotential g x (ψ x)
              let Q := fun u x => η (c, x) •
                bundleGaussianPolynomial (Module.finrank ℝ E) φ (C a) 6 u x
              F t y = deriv (fun u => Q u y) t - L (Q t) y) ∧
            ∀ t : Ioi (0 : ℝ), (t : ℝ) ≤ 1 →
              ‖smoothFormToAlternatingL2 g 2 (F t)‖ ≤ A * (t : ℝ) ^ 2 ∧
              ‖smoothFormToAlternatingL2 g 2
                (((metricHodgeLaplacianTwoForm g o +
                  b • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
                  (F t))‖ ≤ A := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨A, hA, h⟩ := exists_uniform_center_twoForm_cutoff_hodge_norm_bound g o
  let C := 1 + 2 * |b| + b ^ 2
  have hC : 1 ≤ C := by dsimp only [C]; linarith [abs_nonneg b, sq_nonneg b]
  have hAC : A ≤ A * C := le_mul_of_one_le_right hA hC
  refine ⟨A * C, hA.trans hAC, ?_⟩
  intro c
  obtain ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hφ, hcoeff, hgerm, hQ, hF⟩ := h c
  refine ⟨p, r, hr, χ, T, η, hn, hηone, hsupp, hφ, hcoeff, hgerm, hQ, ?_⟩
  intro a ha
  obtain ⟨F, heq, hF⟩ := hF a ha
  refine ⟨F, heq, ?_⟩
  intro t ht1
  obtain ⟨hp, hs⟩ := hF t ht1
  refine ⟨?_, hs b⟩
  have h0 : ‖smoothFormToAlternatingL2 g 2 (F t)‖ ≤ A * (t : ℝ) ^ 4 := by
    simpa only [Nat.mul_zero, Nat.sub_zero, pow_zero, Module.End.one_apply] using hp 0 (by omega)
  have ht2 : (t : ℝ) ^ 2 ≤ 1 := pow_le_one₀ t.property.le ht1
  have ht4 : (t : ℝ) ^ 4 ≤ (t : ℝ) ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg (t : ℝ)) (sub_nonneg.mpr ht2)]
  exact h0.trans ((mul_le_mul_of_nonneg_left ht4 hA).trans
    (mul_le_mul_of_nonneg_right hAC (sq_nonneg _)))

/- Vanishing of the original iterated heat generator gives a zero actual Hodge power. -/
example (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (j : ℕ) (α : DifferentialForm I M 2)
    (h : let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
        metricTwoFormCurvaturePotential g x (ψ x)
      ∀ x, ((L^[j]) (fun y => α y)) x = 0) :
    (metricHodgeLaplacianTwoForm g o ^ j) α = 0 := by
  apply smoothFormToAlternatingL2_injective g 2
  rw [map_zero]
  apply norm_eq_zero.mp
  have hn := norm_sq_smoothFormToAlternatingL2_hodge_pow g o j α
  dsimp only at hn
  simp only [h, MetricFiberData.inner, map_zero, integral_zero] at hn
  exact (sq_eq_zero_iff).mp hn

end IndexTheory
