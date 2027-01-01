import IndexTheory.Analysis.GlobalGaussianParametrixOneZero
import IndexTheory.Analysis.ZeroFormParametrixHeatKernel
import IndexTheory.Analysis.OneFormParametrixHeatKernel

/-!
# Heat kernels in degrees 0 and 1 versus the glued Gaussian parametrix

For a closed oriented Riemannian four-manifold and any open neighbourhood `O` of the diagonal, the
glued Gaussian parametrix `G` in degree 0 (resp. 1) is supported in `O`, has continuous Whitney
transfer, and the true heat kernel satisfies `|G − K| ≤ A t³` (resp. `‖E¹ − G‖ ≤ C t ‖β‖`) for
`0 < t ≤ 1`; in particular off `O` the heat kernel itself is `O(t³)` (resp. `O(t)`).
-/

noncomputable section

namespace IndexTheory


section HeatKernelParametrixCorollaries
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
private abbrev hkpTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [hkpTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
private local instance hkpMeasM : MeasurableSpace M := borel M
private local instance hkpBorelM : BorelSpace M := ⟨rfl⟩

/-- **`Δ₀` heat kernel versus the glued Gaussian parametrix.** On a closed oriented Riemannian
four-manifold, for every open neighbourhood `O` of the diagonal there is a zero-form Gaussian
parametrix `G` (with error `R`) supported in `O`, with the properties of
`exists_global_gaussianParametrix_zeroForm`, such that the scalar heat kernel `K` of `Δ₀` satisfies
`|G t x y 1 − K_t(x, y)| ≤ A t³` and, off `O`, `|K_t(x, y)| ≤ A t³`, for `0 < t ≤ 1`. -/
theorem exists_zeroForm_heatKernel_parametrix_bounds_pow
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N rate : ℕ) (hN : rate + 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ),
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 0 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ∃ A : ℝ, 0 ≤ A ∧ (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        |G t x y (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) (0 : Fin 0 → E) -
          heatKernel g t x y| ≤ A * t ^ (rate + 3)) ∧
        ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M, (y, x) ∉ O → |heatKernel g t x y| ≤ A * t ^ (rate + 3) := by
  obtain ⟨G, R, hheat, -, h3, h4, h1G, -, hS, h2x, hJ⟩ :=
    exists_global_gaussianParametrix_zeroForm_rate g hEnorm W O hO hOdiag N rate hN hd
  obtain ⟨A, hA, hcmp⟩ :=
    exists_zeroForm_parametrix_heatKernel_sub_pow_le g o W G R hheat rate h3 h4 h1G h2x hJ
  refine ⟨G, R, hS, h1G, A, hA, hcmp, fun t ht x y hxy => ?_⟩
  have h := hcmp t ht x y
  rw [(hS t x y hxy).1] at h
  simpa using h


/-- The order-zero comparison specialization. -/
theorem exists_zeroForm_heatKernel_parametrix_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N : ℕ) (hN : 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 0]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 0]→L[ℝ] ℝ),
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 0 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ∃ A : ℝ, 0 ≤ A ∧ (∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M,
        |G t x y (ContinuousAlternatingMap.constOfIsEmpty ℝ E (Fin 0) 1) (0 : Fin 0 → E) -
          heatKernel g t x y| ≤ A * t ^ 3) ∧
        ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : M, (y, x) ∉ O → |heatKernel g t x y| ≤ A * t ^ 3 := by
  simpa only [Nat.zero_add, pow_one] using
    exists_zeroForm_heatKernel_parametrix_bounds_pow g hEnorm o W O hO hOdiag N 0 hN hd

/-- **`Δ₁` heat kernel versus the glued Gaussian parametrix.** On a closed oriented Riemannian
four-manifold, for every open neighbourhood `O` of the diagonal there is a one-form Gaussian
parametrix `G` supported in `O` such that the spectral one-form heat kernel `E¹` satisfies
`|E¹_t(x, y)(ρ_y β) − G_t(x, y)(ρ_y β)| ≤ C t ‖β‖` and, off `O`, `|E¹_t(x, y)(ρ_y β)| ≤ C t ‖β‖`
(fibre metric at `x`), for `0 < t ≤ 1`. -/
theorem exists_oneForm_heatKernel_parametrix_bounds_pow
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N rate : ℕ) (hN : rate + 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ),
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 1 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ (∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ),
        (oneFormMetricData g x).inner
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) _
            (oneFormHeatKernel g o t ht.1 x y (W.ρ 1 y β)) (G t x y (W.ρ 1 y β)))
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) _
            (oneFormHeatKernel g o t ht.1 x y (W.ρ 1 y β)) (G t x y (W.ρ 1 y β))) ≤
            (C * t ^ (rate + 1) * ‖β‖) ^ 2) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
          (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ), (y, x) ∉ O →
          (oneFormMetricData g x).inner (oneFormHeatKernel g o t ht.1 x y (W.ρ 1 y β))
            (oneFormHeatKernel g o t ht.1 x y (W.ρ 1 y β)) ≤ (C * t ^ (rate + 1) * ‖β‖) ^ 2 := by
  obtain ⟨G, R, hheat, -, h3, h4, h1G, -, hS, h2x, hJ, hI⟩ :=
    exists_global_gaussianParametrix_oneForm_rate g hEnorm W O hO hOdiag N rate hN hd
  obtain ⟨C, hC, hcmp⟩ :=
    exists_oneForm_parametrix_heatKernel_sub_pow_le g o W G R hheat rate h3 h4 h1G h2x hJ hI
  refine ⟨G, R, hS, h1G, C, hC, hcmp, fun t ht x y β hxy => ?_⟩
  have h := hcmp t ht x y β
  have h0 : G t x y (W.ρ 1 y β) = 0 := by rw [(hS t x y hxy).1]; rfl
  rw [h0] at h
  convert h using 2 <;> exact (sub_eq_self.mpr rfl).symm

/-- The order-zero comparison specialization. -/
theorem exists_oneForm_heatKernel_parametrix_bounds
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (O : Set (M × M)) (hO : IsOpen O) (hOdiag : ∀ c : M, (c, c) ∈ O)
    (N : ℕ) (hN : 6 ≤ N) (hd : (Module.finrank ℝ E : ℝ) ≤ 4) :
    ∃ G R : ℝ → M → M → (E [⋀^Fin 1]→L[ℝ] ℝ) →L[ℝ] (E [⋀^Fin 1]→L[ℝ] ℝ),
      (∀ (s : ℝ) (x y : M), (y, x) ∉ O → G s x y = 0 ∧ R s x y = 0) ∧
      ContinuousOn (fun q : ℝ × M × M => W.transfer 1 (G q.1) q.2.1 q.2.2) (Ioi 0 ×ˢ univ) ∧
      ∃ C : ℝ, 0 ≤ C ∧ (∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
        (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ),
        (oneFormMetricData g x).inner
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) _
            (oneFormHeatKernel g o t ht.1 x y (W.ρ 1 y β)) (G t x y (W.ρ 1 y β)))
          (@HSub.hSub (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ)
            (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) (TangentSpace 𝓘(ℝ, E) x [⋀^Fin 1]→L[ℝ] ℝ) _
            (oneFormHeatKernel g o t ht.1 x y (W.ρ 1 y β)) (G t x y (W.ρ 1 y β))) ≤
            (C * t * ‖β‖) ^ 2) ∧
        ∀ (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) (x y : M)
          (β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ), (y, x) ∉ O →
          (oneFormMetricData g x).inner (oneFormHeatKernel g o t ht.1 x y (W.ρ 1 y β))
            (oneFormHeatKernel g o t ht.1 x y (W.ρ 1 y β)) ≤ (C * t * ‖β‖) ^ 2 := by
  simpa only [Nat.zero_add, pow_one] using
    exists_oneForm_heatKernel_parametrix_bounds_pow g hEnorm o W O hO hOdiag N 0 hN hd


end HeatKernelParametrixCorollaries


end IndexTheory
