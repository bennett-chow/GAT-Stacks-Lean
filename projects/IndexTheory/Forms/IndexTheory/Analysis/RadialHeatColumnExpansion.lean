import IndexTheory.Analysis.GaussianColumnResidualL2
import IndexTheory.Analysis.GaussianColumnResidualBound
import IndexTheory.Analysis.GaussianColumnEvolution
import IndexTheory.Analysis.RadialGaussianColumnInitialLimit
import IndexTheory.Geometry.RadialGaussianColumnData
import DifferentialGeometry.Geometry.Exponential.Inverse.Branch
import DifferentialGeometry.Geometry.Metric.TensorInner.Tangent.NormDiamond

/-! # The fixed-centre column expansion of the two-form heat kernel

`exists_twoFormHeatKernel_diagonal_column_expansion`: on a compact oriented Riemannian
four-manifold, on the diagonal the actual two-form heat kernel `K(t, p, p) a` differs from
the radial parametrix column `(4πt)^(-2) Σ_{j ≤ 6} t^j U_j a (p)` by `O(t)` in the fibre
metric at `p`, for `0 < t ≤ 1`. The constant depends on the centre `p` and the input `a`.

`exists_twoFormHeatKernel_diagonal_column_expansion_of_residual_bound` is the same statement
conditional on the uniform forcing bound of the Gaussian column, stated as a hypothesis.

The proof glues the abstract column theorem
`exists_twoFormHeat_gaussianColumn_remainder_bound` (remainder engine applied to a global
Gaussian column), the fixed-centre geometric data `exists_radialGaussianColumnData`, the
shifted initial limit `exists_radial_gaussian_column_shifted_initial_limit`, the pointwise
residual bounds `exists_bound_gaussianColumn_heatResidual` and their L² form
`gaussianColumnResidualForm_L2_bounds_of_pointwise`.
-/
noncomputable section


open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology

namespace IndexTheory.Analysis

section Algebra

/-- The Euclidean heat kernel in closed form (copied from the pinned library, where it
is private). -/
private theorem columnExpansion_heatKernel_eq_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {t : ℝ} (ht : 0 < t) (z : E) :
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel t z =
      (4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖z‖ ^ 2 / (4 * t)) := by
  have hsqrt : (Real.sqrt t) ^ Module.finrank ℝ E =
      t ^ ((Module.finrank ℝ E : ℝ) / 2) := by
    rw [Real.rpow_div_two_eq_sqrt _ ht.le, Real.rpow_natCast]
  unfold DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel
    DifferentialGeometry.Analysis.Parabolic.Euclidean.heatScale
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeat
    DifferentialGeometry.Analysis.Parabolic.Euclidean.baseHeatMass
  rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow,
    Real.sq_sqrt ht.le, hsqrt]
  have he : -(4 : ℝ)⁻¹ * (t⁻¹ * ‖z‖ ^ 2) = -‖z‖ ^ 2 / (4 * t) := by ring
  rw [he]
  have hpi : Real.pi / (4 : ℝ)⁻¹ = 4 * Real.pi := by ring
  rw [hpi, ← mul_assoc]
  congr 1
  rw [neg_div, Real.rpow_neg (by positivity), Real.mul_rpow (by positivity) ht.le,
    mul_inv_rev]

/-- A Gaussian polynomial whose energy is half the squared norm of a model vector
wherever the cut-off is nonzero, and whose coefficients carry the squared cut-off, is the
squared cut-off times the Euclidean heat kernel times the uncut polynomial. -/
private theorem gaussian_smul_sum_eq_heatKernel_smul_sum {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (N : ℕ)
    (b u : ℕ → V) (x ey : ℝ) (z : E) {s : ℝ} (hs : 0 < s)
    (hb : ∀ k ≤ N, b k = x ^ 2 • u k) (he : x ≠ 0 → ey = ‖z‖ ^ 2 / 2) :
    ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) * Real.exp (-ey / (2 * s))) •
        ∑ k ∈ Finset.range (N + 1), s ^ k • b k =
      (x ^ 2 * DifferentialGeometry.Analysis.Parabolic.Euclidean.heatKernel s (-z)) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • u j := by
  have hsum : ∑ k ∈ Finset.range (N + 1), s ^ k • b k =
      x ^ 2 • ∑ k ∈ Finset.range (N + 1), s ^ k • u k := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun k hk => by
      rw [hb k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_comm]
  rw [hsum, smul_smul]
  by_cases hx : x = 0
  · rw [hx, zero_pow two_ne_zero, mul_zero, zero_mul]
  · have hexp : -ey / (2 * s) = -‖z‖ ^ 2 / (4 * s) := by
      rw [he hx]
      ring
    rw [columnExpansion_heatKernel_eq_rpow hs, norm_neg, hexp, mul_comm (x ^ 2)]

end Algebra

section Geometry
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
private instance tangentFiberBundle : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)
private instance tangentVectorBundle : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)
private instance tangentSmoothVectorBundle :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev metricTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [metricTangentContinuity (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- The fixed-centre column data and the column expansion up to the forcing bound: the
global energy, the global coefficient forms and the sets consumed by the uniform forcing
bound, the exact forcing on `W`, and the diagonal expansion of the heat kernel in terms
of any constant `A` bounding the forcing. -/
private theorem exists_column_data_and_expansion_of_isMetricNorm
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation I M 4) (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2)
      (W K₁ K₂ : Set M) (c : ℝ),
      (∀ q, 0 ≤ e q) ∧ IsOpen W ∧ IsClosed K₁ ∧ K₁ ⊆ W ∧ IsClosed K₂ ∧
      K₁ ∪ K₂ = Set.univ ∧ 0 < c ∧ (∀ q ∈ K₂, c ≤ e q) ∧
      (∀ q ∈ W, ∀ s : ℝ, 0 < s →
        gaussianColumnDerivForm (Module.finrank ℝ E : ℝ) e he β 6 s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s) q -
            metricTwoFormCurvaturePotential g q
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s q)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e q / (2 * s))) * s ^ 6) •
            (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => β 6 y) q -
              metricTwoFormCurvaturePotential g q (β 6 q))) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ A : ℝ, 0 ≤ A →
        (∀ s ∈ Set.Ioc (0 : ℝ) 1,
          ‖smoothFormToAlternatingL2 g 2
            (gaussianColumnResidualForm g o (Module.finrank ℝ E : ℝ) e he β 6 s)‖ ≤
              A * s ^ 2 ∧
            ‖smoothFormToAlternatingL2 g 2
              (((metricHodgeLaplacianTwoForm g o +
                (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
                  (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
                (gaussianColumnResidualForm g o (Module.finrank ℝ E : ℝ) e he β 6 s))‖ ≤
              A) →
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (twoFormHeatKernel g o t ht p p a -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
            (twoFormHeatKernel g o t ht p p a -
              ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
            ≤ (C * A * t) ^ 2 := by
  have hd : (Module.finrank ℝ E : ℝ) = 4 := by
    rw [o.dimension_eq]
    norm_num
  obtain ⟨C, hC, hcol⟩ := exists_twoFormHeat_gaussianColumn_remainder_bound g o
  obtain ⟨B, hB⟩ := exists_exponentialInverseBranch_zero_mem g hEnorm p
  obtain ⟨U₀, hU₀, hpU₀, -, hlim⟩ :=
    exists_radial_gaussian_column_shifted_initial_limit g o p 6
  obtain ⟨χ, e, W, K₁, K₂, c, hχ, hχp, hχs, -, hβ, he, he0, hep, heχ, hW, hK₁, -, hK₁W,
    hK₂, hcover, hc, hcK₂, -, hres⟩ :=
    exists_radialGaussianColumnData g hEnorm p B hB 6 hU₀ hpU₀
  obtain ⟨β, hβ⟩ := hβ a
  obtain ⟨P', hP', hP'lim⟩ := hlim χ hχ hχp (hχs.trans Set.inter_subset_left) a
  refine ⟨e, he, β, W, K₁, K₂, c, he0, hW, hK₁, hK₁W, hK₂, hcover, hc, hcK₂, ?_,
    C, hC, fun A hA hF t ht ht1 => ?_⟩
  · -- the exact forcing on `W`
    intro q hq s hs
    have h := hres a q hq s hs
    have hpoly : bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
        (fun j y => χ y ^ 2 • radialHeatCoefficientSection g p j a y) 6 =
        bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) 6 := by
      funext r y
      have hsum : ∑ k ∈ Finset.range (6 + 1),
            r ^ k • (χ y ^ 2 • radialHeatCoefficientSection g p k a y) =
          ∑ k ∈ Finset.range (6 + 1), r ^ k • β k y :=
        Finset.sum_congr rfl fun k hk => by
          rw [hβ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) y]
      change ((4 * Real.pi * r) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e y / (2 * r))) •
            ∑ k ∈ Finset.range (6 + 1),
              r ^ k • (χ y ^ 2 • radialHeatCoefficientSection g p k a y) =
        ((4 * Real.pi * r) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e y / (2 * r))) • ∑ k ∈ Finset.range (6 + 1), r ^ k • β k y
      rw [hsum]
    have hlast : (fun y => χ y ^ 2 • radialHeatCoefficientSection g p 6 a y) =
        fun y => β 6 y := funext fun y => (hβ 6 le_rfl y).symm
    rw [← hβ 6 le_rfl q, hpoly, hlast] at h
    rw [← (hasDerivAt_gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β 6 hs q).deriv]
    exact h
  · -- the expansion from a forcing bound
    have hPeq : ∀ s : ℝ, 0 < s →
        gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β 6 s = P' s := by
      intro s hs
      refine DFunLike.ext _ _ fun y => ?_
      rw [hP' s hs y, gaussianColumnForm_apply]
      exact gaussian_smul_sum_eq_heatKernel_smul_sum 6 (fun k => β k y)
        (fun k => radialHeatCoefficientSection g p k a y) (χ y) (e y)
        ((framedExpDiffeo g p).symm y) hs (fun k hk => hβ k hk y)
        (fun hne => heχ y (subset_closure hne))
    have hcentre : gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β 6 t p =
        ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
          ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p := by
      have hsum : ∑ k ∈ Finset.range (6 + 1), t ^ k • β k p =
          ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p :=
        Finset.sum_congr rfl fun k hk => by
          rw [hβ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) p, hχp, one_pow, one_smul]
      rw [gaussianColumnForm_apply]
      change ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e p / (2 * t))) • ∑ k ∈ Finset.range (6 + 1), t ^ k • β k p = _
      rw [hsum, hep, neg_zero, zero_div, Real.exp_zero, mul_one, hd]
    have hk := hcol A hA (Module.finrank ℝ E : ℝ) e he β 6 t ht ht1
      (fun s hs => (hF s ⟨hs.1, hs.2.le.trans ht1⟩).1)
      (fun s hs => (hF s ⟨hs.1, hs.2.le.trans ht1⟩).2) p
      (twoFormHeatKernel g o t ht p p a) (by
        refine (hP'lim t ht p).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with ε hε
        beta_reduce
        rw [hPeq ε hε])
    rw [hcentre] at hk
    exact hk

private theorem exists_column_expansion_of_isMetricNorm_of_residual_bound
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation I M 4) (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (hbound : ∀ (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
      (β : ℕ → DifferentialForm I M 2) (W K₁ K₂ : Set M) (c : ℝ),
      (∀ q, 0 ≤ e q) → IsOpen W → IsClosed K₁ → K₁ ⊆ W → IsClosed K₂ →
      K₁ ∪ K₂ = Set.univ → 0 < c → (∀ q ∈ K₂, c ≤ e q) →
      (∀ q ∈ W, ∀ s : ℝ, 0 < s →
        gaussianColumnDerivForm (Module.finrank ℝ E : ℝ) e he β 6 s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s) q -
            metricTwoFormCurvaturePotential g q
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s q)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e q / (2 * s))) * s ^ 6) •
            (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => β 6 y) q -
              metricTwoFormCurvaturePotential g q (β 6 q))) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ‖smoothFormToAlternatingL2 g 2
          (gaussianColumnResidualForm g o (Module.finrank ℝ E : ℝ) e he β 6 s)‖ ≤
            A * s ^ 2 ∧
          ‖smoothFormToAlternatingL2 g 2
            (((metricHodgeLaplacianTwoForm g o +
              (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
                (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
              (gaussianColumnResidualForm g o (Module.finrank ℝ E : ℝ) e he β 6 s))‖ ≤
            A) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      (twoFormMetricData g p).inner
        (twoFormHeatKernel g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        (twoFormHeatKernel g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        ≤ (A * t) ^ 2 := by
  obtain ⟨e, he, β, W, K₁, K₂, c, he0, hW, hK₁, hK₁W, hK₂, hcover, hc, hcK₂, hres, C, hC,
    hexp⟩ := exists_column_data_and_expansion_of_isMetricNorm g hEnorm o p a
  obtain ⟨A, hA, hF⟩ := hbound e he β W K₁ K₂ c he0 hW hK₁ hK₁W hK₂ hcover hc hcK₂ hres
  exact ⟨C * A, mul_nonneg hC hA, fun t ht ht1 => hexp A hA hF t ht ht1⟩

end Geometry

section Adapter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Instance adapter: a statement about a smooth Riemannian metric on a compact manifold
may be proved with the Riemannian bundle structure, the Riemannian distance and its
completeness available as instances. -/
private theorem of_riemannianBundle_instances (g : SmoothRiemannianMetric I M)
    {motive : Prop}
    (h : ∀ [RiemannianBundle (fun x : M => TangentSpace I x)] [PseudoEMetricSpace M]
      [IsRiemannianManifold I M] [CompleteSpace M]
      [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)],
      IsMetricNorm g → motive) : motive := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : PseudoEMetricSpace M := PseudoEMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := inferInstance
  have hEnorm : IsMetricNorm g := isMetricNorm_of_riemannianBundle g
  exact h hEnorm

end Adapter

section FixedCentre
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Fixed-centre column expansion, conditional on the uniform forcing bound.** If the
forcing of every global Gaussian column of order six with a nonnegative energy, an exact
last-source residual on an open set `W`, and a positive energy gap on a closed set `K₂`
which together with a closed subset `K₁` of `W` covers the manifold, is `O(s²)` in L² and
bounded after two shifted Hodge Laplacians, then the two-form heat kernel on the diagonal
differs from the radial parametrix column of order six by `O(t)`. The hypothesis is
discharged in `exists_twoFormHeatKernel_diagonal_column_expansion`. -/
theorem exists_twoFormHeatKernel_diagonal_column_expansion_of_residual_bound
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)
    (hbound : ∀ (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e)
      (β : ℕ → DifferentialForm I M 2) (W K₁ K₂ : Set M) (c : ℝ),
      (∀ q, 0 ≤ e q) → IsOpen W → IsClosed K₁ → K₁ ⊆ W → IsClosed K₂ →
      K₁ ∪ K₂ = Set.univ → 0 < c → (∀ q ∈ K₂, c ≤ e q) →
      (∀ q ∈ W, ∀ s : ℝ, 0 < s →
        gaussianColumnDerivForm (Module.finrank ℝ E : ℝ) e he β 6 s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s) q -
            metricTwoFormCurvaturePotential g q
              (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e
                (fun j y => β j y) 6 s q)) =
          (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e q / (2 * s))) * s ^ 6) •
            (rawBundleConnLap g ((LeviCivita g).alternating 2) (fun y => β 6 y) q -
              metricTwoFormCurvaturePotential g q (β 6 q))) →
      ∃ A : ℝ, 0 ≤ A ∧ ∀ s ∈ Set.Ioc (0 : ℝ) 1,
        ‖smoothFormToAlternatingL2 g 2
          (gaussianColumnResidualForm g o (Module.finrank ℝ E : ℝ) e he β 6 s)‖ ≤
            A * s ^ 2 ∧
          ‖smoothFormToAlternatingL2 g 2
            (((metricHodgeLaplacianTwoForm g o +
              (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
                (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
              (gaussianColumnResidualForm g o (Module.finrank ℝ E : ℝ) e he β 6 s))‖ ≤
            A) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      (twoFormMetricData g p).inner
        (twoFormHeatKernel g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        (twoFormHeatKernel g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        ≤ (A * t) ^ 2 := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  exact of_riemannianBundle_instances g fun hEnorm =>
    exists_column_expansion_of_isMetricNorm_of_residual_bound g hEnorm o p a hbound

/-- **Fixed-centre column expansion of the two-form heat kernel.** On a compact oriented
Riemannian four-manifold, for every centre `p` and every two-covector `a` at `p`, the heat
kernel on the diagonal `K(t, p, p) a` differs from the radial parametrix column of order
six, `(4πt)^(-2) Σ_{j ≤ 6} t^j U_j a (p)`, by at most `A * t` in the fibre metric at `p`,
for all `0 < t ≤ 1`. The constant `A` depends on `p` and `a`. -/
theorem exists_twoFormHeatKernel_diagonal_column_expansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (p : M)
    (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      (twoFormMetricData g p).inner
        (twoFormHeatKernel g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        (twoFormHeatKernel g o t ht p p a -
          ((4 * Real.pi * t) ^ (-(4 : ℝ) / 2)) •
            ∑ j ∈ Finset.range (6 + 1), t ^ j • radialHeatCoefficientSection g p j a p)
        ≤ (A * t) ^ 2 := by
  have hd : (Module.finrank ℝ E : ℝ) = 4 := by
    rw [o.dimension_eq]
    norm_num
  refine exists_twoFormHeatKernel_diagonal_column_expansion_of_residual_bound g o p a
    fun e he β W K₁ K₂ c he0 hW hK₁ hK₁W hK₂ hcover hc hcK₂ hres => ?_
  obtain ⟨A₁, -, hA₁⟩ := exists_bound_gaussianColumn_heatResidual g he he0 β hd.le
    (le_refl 6) hW hK₁.isCompact hK₂.isCompact hK₁W hcover hc hcK₂
    (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) hres
  have hL2 := gaussianColumnResidualForm_L2_bounds_of_pointwise g o
    (Module.finrank ℝ E : ℝ) e he β 6 A₁ (fun s hs q => (hA₁ s hs q).1)
    (fun s hs q => (hA₁ s hs q).2)
  exact ⟨_, Real.sqrt_nonneg _, fun s hs => ⟨hL2.1 s hs, hL2.2 s hs⟩⟩

end FixedCentre

end IndexTheory.Analysis
