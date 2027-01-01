import Continuation.SignatureResidualIntegral.NativeIntegral
import Continuation.SignatureForcingNorm.HodgePower
import Continuation.SignatureForcingNorm.ShiftedSquare

/-! Global residual bounds for bounded actual initial two-form metric energy. -/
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

/-- The literal original cutoff residual is realized by one family of actual smooth forms.
Its Hodge powers have uniform t^4, t^2 and constant bounds in the actual alternating Hilbert
range, and every scalar-shifted square is uniformly controlled on the same family. -/
theorem exists_uniform_center_twoForm_cutoff_hodge_norm_bound
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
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
              (∀ j ≤ 2, ‖smoothFormToAlternatingL2 g 2
                ((metricHodgeLaplacianTwoForm g o ^ j) (F t))‖ ≤ A * (t : ℝ) ^ (4 - 2 * j)) ∧
              ∀ b : ℝ, ‖smoothFormToAlternatingL2 g 2
                (((metricHodgeLaplacianTwoForm g o +
                  b • (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
                  (F t))‖ ≤ A * (1 + 2 * |b| + b ^ 2) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  obtain ⟨B, hB, h⟩ := exists_uniform_center_twoForm_cutoff_residual_integral_bound
    g o.dimension_eq
  let A := Real.sqrt (B * (riemannianVolumeMeasure I M g univ).toReal)
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  refine ⟨A, hA, ?_⟩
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
  let L := fun ψ y => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ y -
    metricTwoFormCurvaturePotential g y (ψ y)
  let Q := fun u y => η (c, y) • bundleGaussianPolynomial (Module.finrank ℝ E) φ C 6 u y
  have hη : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun y : M => η (c, y)) :=
    η.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hsupport : tsupport (fun y : M => η (c, y)) ⊆ {y | (c, y) ∈ χ.target} := by
    intro y hy
    by_contra hnot
    have hnots : (c, y) ∉ tsupport η := fun hs => hnot (hsupp hs)
    have heq := (notMem_tsupport_iff_eventuallyEq.mp hnots).comp_tendsto
      ((continuous_const.prodMk continuous_id).continuousAt (x := y))
    exact (notMem_tsupport_iff_eventuallyEq.mpr heq) hy
  have hR (t : Ioi (0 : ℝ)) :
      ContMDiff I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun y => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
          (E := fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) y
          (deriv (fun u => Q u y) t - L (Q t) y)) :=
    contMDiff_iterate_cutoff_twoFormGaussianResidual g
      (χ.open_target.preimage (continuous_const.prodMk continuous_id)) hφ hη hsupport
      6 0 (fun k _ => hC a k) t.property
  let F : Ioi (0 : ℝ) → DifferentialForm I M 2 := fun t =>
    ⟨fun y => deriv (fun u => Q u y) t - L (Q t) y, hR t⟩
  refine ⟨F, fun _ _ => rfl, ?_⟩
  intro t ht1
  have hp (j : ℕ) (hj : j ≤ 2) :
      ‖smoothFormToAlternatingL2 g 2 ((metricHodgeLaplacianTwoForm g o ^ j) (F t))‖ ≤
        A * (t : ℝ) ^ (4 - 2 * j) := by
    apply norm_smoothFormToAlternatingL2_hodge_pow_le_of_pointwise g o j (4 - 2 * j)
      (F t) hB t.property.le
    dsimp only
    intro y
    have hb := (hbound a ha t ⟨t.property, ht1⟩ j hj).2.2.2 y
    have hexp : 8 - 4 * j = 2 * (4 - 2 * j) := by omega
    change (twoFormMetricData g y).inner
      (((L^[j]) (fun z => deriv (fun u => Q u z) t - L (Q t) z)) y)
      (((L^[j]) (fun z => deriv (fun u => Q u z) t - L (Q t) z)) y) ≤ _
    rw [hexp] at hb
    exact hb
  refine ⟨hp, ?_⟩
  intro b
  have hp' (j : ℕ) (hj : j ≤ 2) :
      ‖smoothFormToAlternatingL2 g 2 ((metricHodgeLaplacianTwoForm g o ^ j) (F t))‖ ≤ A :=
    (hp j hj).trans (mul_le_of_le_one_right hA (pow_le_one₀ t.property.le ht1))
  have h0 : ‖smoothFormToAlternatingL2 g 2 (F t)‖ ≤ A := by
    simpa only [pow_zero, Module.End.one_apply] using hp' 0 (by omega)
  have h1 : ‖smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o (F t))‖ ≤ A := by
    simpa only [pow_one] using hp' 1 (by omega)
  have h2 := hp' 2 (le_refl 2)
  have hb := LinearMap.norm_map_shifted_sq_le (metricHodgeLaplacianTwoForm g o)
    (smoothFormToAlternatingL2 g 2) b (F t)
  calc
    _ ≤ ‖smoothFormToAlternatingL2 g 2 ((metricHodgeLaplacianTwoForm g o ^ 2) (F t))‖ +
        2 * |b| * ‖smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o (F t))‖ +
        b ^ 2 * ‖smoothFormToAlternatingL2 g 2 (F t)‖ := hb
    _ ≤ A + 2 * |b| * A + b ^ 2 * A := add_le_add
      (add_le_add h2 (mul_le_mul_of_nonneg_left h1 (by positivity)))
      (mul_le_mul_of_nonneg_left h0 (sq_nonneg b))
    _ = _ := by ring

end IndexTheory
