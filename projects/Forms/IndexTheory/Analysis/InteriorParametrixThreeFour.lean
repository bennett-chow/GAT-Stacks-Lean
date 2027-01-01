import IndexTheory.Analysis.InteriorParametrixPackage
import IndexTheory.Analysis.InteriorParametrixStar
import IndexTheory.Analysis.TwoFormParametrixHeatKernel

/-!
# Packaged interior parametrices in degrees 3 and 4

The degree-one and degree-zero packages conjugated by the Hodge star: `G³ = ⋆₁ G¹ ⋆₁⁻¹` for
`Δ₃ = d₂ δ₃ + δ₄ d₃` and `G⁴ = ⋆₀ G⁰ ⋆₄` for `Δ₄ = d₃ δ₄`, each with support in `O`, (P1), (P2) in
both variables, (P3), (P4') and the weak heat equation (`IsInteriorParametrix`). Also the
degree-two comparison of the glued Gaussian parametrix with the true heat kernel,
`‖E²_t − G_t‖ ≤ C t` (and `‖E²_t‖ ≤ C t` off `O`).
-/

noncomputable section

namespace IndexTheory

section InteriorParametrixThreeFour
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Curvature
open Analysis
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]

private local instance ip34MeasM : MeasurableSpace M := borel M
private local instance ip34BorelM : BorelSpace M := ⟨rfl⟩

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
private abbrev ip34TangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [ip34TangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- **Packaged interior parametrix for `Δ₃ = d₂ δ₃ + δ₄ d₃`** (closed oriented Riemannian
four-manifold, every open neighbourhood `O` of the diagonal): the degree-one package conjugated by
the Hodge star, with support in `O`, (P1), (P2) in both variables, (P3), (P4') and the weak heat
equation for `metricHodgeLaplacianThreeForm`. -/
theorem exists_interiorParametrix_threeForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O) :
    ∃ (A : ℝ) (G R : ℝ → M → M → (E [⋀^Fin 3]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 3]→L[ℝ] ℝ)),
      IsInteriorParametrix g W O (metricHodgeLaplacianThreeForm g o) A G R := by
  obtain ⟨A, G, R, h⟩ := exists_interiorParametrix_oneForm g hEnorm o W O hO hOdiag
  obtain ⟨A', h'⟩ := IsInteriorParametrix.threeForm_of_oneForm o
    (show IsInteriorParametrix g W O (metricHodgeLaplacianOneForm g o) A G R from h)
  exact ⟨A', _, _, h'⟩

/-- **Packaged interior parametrix for `Δ₄ = d₃ δ₄`**: the degree-zero package conjugated by the
Hodge star, with support in `O`, (P1), (P2) in both variables, (P3), (P4') and the weak heat
equation for `metricHodgeLaplacianFourForm`. -/
theorem exists_interiorParametrix_fourForm
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O) :
    ∃ (A : ℝ) (G R : ℝ → M → M → (E [⋀^Fin 4]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 4]→L[ℝ] ℝ)),
      IsInteriorParametrix g W O (metricHodgeLaplacianFourForm g o) A G R := by
  obtain ⟨A, G, R, h⟩ := exists_interiorParametrix_zeroForm g hEnorm o W O hO hOdiag
  obtain ⟨A', h'⟩ := IsInteriorParametrix.fourForm_of_zeroForm o
    (show IsInteriorParametrix g W O (metricHodgeLaplacianZeroForm g o) A G R from h)
  exact ⟨A', _, _, h'⟩

/-- **`Δ₂` heat kernel versus the glued Gaussian parametrix.** On a closed oriented Riemannian
four-manifold, for every open neighbourhood `O` of the diagonal there is a two-form Gaussian
parametrix `G` supported in `O` such that the spectral two-form heat kernel `E²` satisfies
`|E²_t(x, y)(ρ_y β) − G_t(x, y)(ρ_y β)| ≤ C t ‖β‖` and, off `O`, `|E²_t(x, y)(ρ_y β)| ≤ C t ‖β‖`
(fibre metric at `x`), for `0 < t ≤ 1`. -/
theorem exists_twoForm_heatKernel_parametrix_bounds_pow
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N rate : ℕ) (hN : rate + 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ (∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
        (twoFormMetricData g x).inner
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β)))
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β))) ≤
            (C * t ^ (rate + 1) * ‖β‖) ^ 2) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
          (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ), (y, x) ∉ O →
          (twoFormMetricData g x).inner (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β))
            (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) ≤ (C * t ^ (rate + 1) * ‖β‖) ^ 2 := by
  obtain ⟨G, R, hheat, -, h3, h4, h1G, -, hS, h2x, hJ, hI⟩ :=
    exists_global_gaussianParametrix_twoForm_rate g hEnorm W O hO hOdiag N rate hN hd
  obtain ⟨C, hC, hcmp⟩ :=
    exists_twoForm_parametrix_heatKernel_sub_pow_le g o W G R hheat rate h3 h4 h1G h2x hJ hI
  refine ⟨G, R, hS, h1G, C, hC, hcmp, fun t ht x y β hxy => ?_⟩
  have h := hcmp t ht x y β
  have h0 : G t x y (W.ρ 2 y β) = 0 := by rw [(hS t x y hxy).1]; rfl
  rw [h0] at h
  convert h using 2 <;> exact (sub_eq_self.mpr rfl).symm

/-- The linear-error specialization. -/
theorem exists_twoForm_heatKernel_parametrix_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N : ℕ) (hN : 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 2 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ (∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ),
        (twoFormMetricData g x).inner
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β)))
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 2]→L[ℝ] ℝ) _
            (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) (G t x y (W.ρ 2 y β))) ≤
            (C * t * ‖β‖) ^ 2) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
          (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ), (y, x) ∉ O →
          (twoFormMetricData g x).inner (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β))
            (twoFormHeatKernel g o t ht.1 x y (W.ρ 2 y β)) ≤ (C * t * ‖β‖) ^ 2 := by
  simpa only [Nat.zero_add, pow_one] using
    exists_twoForm_heatKernel_parametrix_bounds_pow g hEnorm o W O hO hOdiag N 0 hN hd


end InteriorParametrixThreeFour

end IndexTheory
