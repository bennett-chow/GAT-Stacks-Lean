import IndexTheory.Analysis.InteriorParametrixPackage
import IndexTheory.Analysis.InteriorParametrixStar
import IndexTheory.Analysis.TwoFormParametrixHeatKernel
import IndexTheory.Analysis.ParametrixDiagonalStarTrace
import IndexTheory.Analysis.ParametrixDiagonalStarTraceIntegral

/-!
# The degree-two interior parametrix with its diagonal star-trace limit

On a closed oriented Riemannian four-manifold (model `Euclidean4`), for every open neighbourhood
`O` of the diagonal, there is a degree-two interior parametrix `(A, G, R)` for
`Δ₂ = metricHodgeLaplacianTwoForm` (support in `O`, (P1), (P2) in both variables, (P3), (P4'),
weak heat equation) whose diagonal star trace converges to the signature density uniformly:
`|tr(⋆ G_t(x, x)) − metricSignatureDensity4 g o x| ≤ C t` for `0 < t ≤ 1` and all `x`.
-/

noncomputable section

namespace IndexTheory

section InteriorParametrixTwoFormBound
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open Analysis
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]

private local instance iptMeasM : MeasurableSpace M := borel M
private local instance iptBorelM : BorelSpace M := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
private abbrev iptTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [iptTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- **Degree-two interior parametrix together with its heat-kernel comparison.** The package
`(A, G, R)` for `Δ₂` of `exists_interiorParametrix_twoForm`, built from the same `G`, satisfies
`|E²_t(x, y)(ρ_y β) − G_t(x, y)(ρ_y β)| ≤ C t ‖β‖` (fibre metric at `x`) for `0 < t ≤ 1`. -/
theorem exists_interiorParametrix_twoForm_heatKernel_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O) :
    ∃ (A : ℝ) (G R : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ)),
      IsInteriorParametrix g W O (metricHodgeLaplacianTwoForm g o) A G R ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
        (twoFormMetricData g x).inner
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β)))
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β))) ≤
          (C * t * ‖β‖) ^ 2 := by
  obtain ⟨G, R, hheat, hP2, hP3, h4, h1G, h1R, hS, hP2x, hJ, hI⟩ :=
    exists_global_gaussianParametrix_twoForm g hEnorm W O hO hOdiag 6 le_rfl
      (by rw [o.dimension_eq]; norm_num)
  obtain ⟨C, hC0, hC⟩ :=
    exists_twoForm_parametrix_heatKernel_sub_le g o W G R hheat hP3 h4 h1G hP2x hJ hI
  obtain ⟨A2, hA2, h2⟩ := hP2
  obtain ⟨A3, hA3, h3⟩ := hP3
  obtain ⟨A4, hA4, h2x⟩ := hP2x
  refine ⟨max A2 (max A3 A4), G, R, ⟨le_max_of_le_left hA2, hS, h1G, h1R,
    fun s hs x => (h2 s hs x).trans (le_max_left _ _),
    fun s hs y => (h2x s hs y).trans (le_max_of_le_right (le_max_right _ _)),
    fun s hs x y => (h3 s hs x y).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_left _ _)) (sq_nonneg s)), h4, ?_⟩, C, hC0, hC⟩
  intro y b h s hs
  have hadj : ∀ α β : DifferentialForm 𝓘(ℝ, E) M 2,
      metricFormL2Inner g (metricHodgeLaplacianTwoForm g o α) β =
        metricFormL2Inner g α (metricHodgeLaplacianTwoForm g o β) := by
    intro α β
    have h := hodgeLaplacianTwoFormL2_isFormalAdjoint g
      ⟨smoothFormToAlternatingL2 g 2 α, smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o α⟩
      ⟨smoothFormToAlternatingL2 g 2 β, smoothFormToAlternatingL2_mem_hodgeLaplacianTwoFormL2_domain g o β⟩
    rw [hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2,
      hodgeLaplacianTwoFormL2_smoothFormToAlternatingL2] at h
    change inner ℝ (smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o α))
      (smoothFormToAlternatingL2 g 2 β) = inner ℝ (smoothFormToAlternatingL2 g 2 α)
      (smoothFormToAlternatingL2 g 2 (metricHodgeLaplacianTwoForm g o β)) at h
    rw [smoothFormToAlternatingL2_inner, smoothFormToAlternatingL2_inner] at h
    have hf : ((2 : ℕ).factorial : ℝ) ≠ 0 := by norm_num
    exact mul_left_cancel₀ hf h
  exact hasDerivAt_integral_inner_of_strong_heat g (metricTwoFormCurvaturePotential g)
    (metricHodgeLaplacianTwoForm g o)
    (fun α x => metricHodgeLaplacianTwoForm_apply_eq_neg_rawBundleConnLap_sub g o α x)
    hadj G R hheat hJ y b h hs

end InteriorParametrixTwoFormBound

section InteriorParametrixDiagonal
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open Analysis
open scoped Manifold ContDiff

variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M] [CompactSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, Euclidean4) M)]

private local instance ipdMeasM : MeasurableSpace M := borel M
private local instance ipdBorelM : BorelSpace M := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, Euclidean4) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, Euclidean4) M] [CompleteSpace M]
private abbrev ipdTangentContinuity :=
  IsContinuousRiemannianBundle Euclidean4 (fun x : M => TangentSpace 𝓘(ℝ, Euclidean4) x)
variable [ipdTangentContinuity (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- **Degree-two interior parametrix with uniform diagonal star-trace limit.** On a closed
oriented Riemannian four-manifold, for every open neighbourhood `O` of the diagonal there is an
interior parametrix `(A, G, R)` for `Δ₂` (`IsInteriorParametrix`) such that
`|tr(⋆ G_t(x, x)) − L(x)| ≤ C t` for `0 < t ≤ 1` and all `x`, where `L = metricSignatureDensity4`;
in particular `tr(⋆ G_t(x, x)) → L(x)` uniformly as `t → 0⁺`, and
`∫ φ tr(⋆ G_t(x, x)) dμ → ∫ φ L dμ` for every measure `μ` and integrable weight `φ`. -/
theorem exists_interiorParametrix_twoForm_starTrace
    (g : SmoothRiemannianMetric 𝓘(ℝ, Euclidean4) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, Euclidean4) M 4) (W : Whitney.Data Euclidean4 M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O) :
    ∃ (A : ℝ) (G R : ℝ → M → M →
        (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (Euclidean4 [⋀^Fin 2]→L[ℝ] ℝ)),
      IsInteriorParametrix g W O (metricHodgeLaplacianTwoForm g o) A G R ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x : M,
        |LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
            ((metricHodgeStarTwoFormEndomorphism g o x).comp (G t x x)).toLinearMap -
          metricSignatureDensity4 g o x| ≤ C * t) ∧
      TendstoUniformly (fun (t : ℝ) (x : M) =>
          LinearMap.trace ℝ (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
            ((metricHodgeStarTwoFormEndomorphism g o x).comp (G t x x)).toLinearMap)
        (metricSignatureDensity4 g o) (𝓝[>] 0) ∧
      ∀ (μ : Measure M) (φ : M → ℝ), Integrable φ μ →
        Tendsto (fun t : ℝ => ∫ x, φ x * LinearMap.trace ℝ
            (TangentSpace 𝓘(ℝ, Euclidean4) x [⋀^Fin 2]→L[ℝ] ℝ)
            ((metricHodgeStarTwoFormEndomorphism g o x).comp (G t x x)).toLinearMap ∂μ)
          (𝓝[>] 0) (𝓝 (∫ x, φ x * metricSignatureDensity4 g o x ∂μ)) := by
  have : NeZero (Module.finrank ℝ Euclidean4) := ⟨by simp⟩
  obtain ⟨A, G, R, hP, C, -, hC⟩ :=
    exists_interiorParametrix_twoForm_heatKernel_bound g hEnorm o W O hO hOdiag
  exact ⟨A, G, R, hP,
    exists_abs_starTrace_sub_metricSignatureDensity4_le_of_heatKernel_bound g o W G C
      (fun t ht x β => hC t ht x x β),
    tendstoUniformly_starTrace_metricSignatureDensity4_of_heatKernel_bound g o W G C
      (fun t ht x β => hC t ht x x β),
    fun μ φ hφ => tendsto_integral_mul_starTrace_of_heatKernel_bound g o W G hP.2.2.1 C
      (fun t ht x β => hC t ht x x β) μ φ hφ⟩

end InteriorParametrixDiagonal

end IndexTheory
