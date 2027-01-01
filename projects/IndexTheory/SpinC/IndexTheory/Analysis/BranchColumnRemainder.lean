import IndexTheory.Analysis.GaussianColumnResidualL2
import IndexTheory.Analysis.BranchGaussianBanachApproximation

/-! # The per-centre column theorem in branch form

For a centre `p`, an inverse branch `B` of the exponential map at `p`, a cutoff `χ` with
`χ p = 1` supported star-convexly in the branch, a smooth global energy `e` equal to the
branch energy on the support of `χ` and coefficient forms `β j = χ • α j`, `j ≤ N`, the
Gaussian column is `P s = (4πs)^(-n/2) exp(-e/(2s)) Σ_{j ≤ N} s^j β_j`.

* `exists_twoFormHeatKernel_gaussianColumn_remainder_bound`: the column remainder engine in
  kernel form. L² forcing bounds with constant `A` on `0 < s ≤ 1` and the shifted initial
  limit `K(t, x, p) a` give `|K(t, x, p) a - P t x| ≤ C A t`.
* `exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound`: the per-centre column
  theorem. Pointwise bounds with constant `A₁` on the raw residual of the column and on its
  second shifted iterate give `|K(t, x, p) (α 0 p) - P t x| ≤ C √(2 vol(M) A₁) t` for
  `0 < t ≤ 1`, with one constant `C` for all centres, branches, cutoffs and columns.

The second theorem glues three results: the engine
`exists_twoFormHeat_gaussianColumn_remainder_bound`, the pointwise-to-L² conversion
`gaussianColumnResidualForm_L2_bounds_of_pointwise` of the forcing, and the branch initial
limit `tendsto_twoFormHeat_shifted_branch_gaussian_column`.
-/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology BigOperators
namespace IndexTheory.Analysis

section Kernel
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Kernel column remainder for Gaussian columns.** If the forcing of a global Gaussian
column satisfies the two L² bounds of the column remainder engine on `0 < s ≤ 1` with
constant `A`, and the heat flow of the column at the moving time `t - ε` converges at `x`
to the heat-kernel column `K(t, x, p) a`, then the kernel column differs from the Gaussian
column at `(t, x)` by at most `C A t` in the fibre metric, with `C` depending only on the
metric and the orientation. -/
theorem exists_twoFormHeatKernel_gaussianColumn_remainder_bound
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ), 0 ≤ A → ∀ (d : ℝ) (e : M → ℝ)
      (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (β : ℕ → DifferentialForm I M 2) (N : ℕ),
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖smoothFormToAlternatingL2 g 2
        (gaussianColumnResidualForm g o d e he β N s)‖ ≤ A * s ^ 2) →
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ‖smoothFormToAlternatingL2 g 2
        (((metricHodgeLaplacianTwoForm g o +
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) •
            (LinearMap.id : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2)) ^ 2)
          (gaussianColumnResidualForm g o d e he β N s))‖ ≤ A) →
      ∀ (p : M) (a : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ x : M,
      Tendsto (fun ε => if h : 0 < t - ε then
          smoothTwoFormHeatSemigroup g o (t - ε) h
            (smoothFormToAlternatingL2 g 2 (gaussianColumnForm d e he β N ε)) x
          else 0) (𝓝[>] 0) (𝓝 (twoFormHeatKernel g o t ht x p a)) →
      (twoFormMetricData g x).inner
          (twoFormHeatKernel g o t ht x p a - gaussianColumnForm d e he β N t x)
          (twoFormHeatKernel g o t ht x p a - gaussianColumnForm d e he β N t x) ≤
        (C * A * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_twoFormHeat_gaussianColumn_remainder_bound g o
  refine ⟨C, hC, fun A hA d e he β N hF hΛF p a t ht ht1 x hlim => ?_⟩
  exact h A hA d e he β N t ht ht1
    (fun s hs => hF s ⟨hs.1, hs.2.le.trans ht1⟩)
    (fun s hs => hΛF s ⟨hs.1, hs.2.le.trans ht1⟩)
    x (twoFormHeatKernel g o t ht x p a) hlim

end Kernel

section Branch
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle I M)]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
private abbrev branchRemainderTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [branchRemainderTangentContinuity (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Per-centre column theorem in branch form.** There is a constant `C`, depending only on
the metric and the orientation, such that for every centre `p`, every inverse branch `B` of
the exponential map at `p`, every continuous cutoff `χ` with `χ p = 1` whose support is
star-convexly contained in the branch, every smooth energy `e` equal to the branch energy on
the support of `χ`, and all coefficient forms `β j = χ • α j`, `j ≤ N`: if on `0 < s ≤ 1`
the raw residual `R s = P' s - L (P s)` of the Gaussian column `P` is pointwise `≤ A₁ s⁴` in
the squared exterior metric and its second iterate under the shifted pointwise operator
`σ ↦ c₀ σ - L σ`, `c₀ = ‖K‖ + 1`, is pointwise `≤ A₁`, then for `0 < t ≤ 1` the heat-kernel
column `K(t, x, p) (α 0 p)` differs from the Gaussian column at `(t, x)` by at most
`C √(2 vol(M) A₁) t` in the fibre metric. The column enters the bound only through `A₁`. -/
theorem exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (hEnorm : IsMetricNorm g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : M) (B : ExponentialInverseBranch g hEnorm p) (χ : M → ℝ),
      Continuous χ → χ p = 1 →
      (∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
        U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U) →
      ∀ (e : M → ℝ) (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e),
      (∀ y ∈ tsupport χ, e y = branchEnergy g B y) →
      ∀ (α β : ℕ → DifferentialForm I M 2) (N : ℕ),
      (∀ j ≤ N, ∀ y, β j y = χ y • α j y) →
      ∀ (A₁ : ℝ),
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (gaussianColumnDerivForm (Module.finrank ℝ E : ℝ) e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N s y) q -
            metricTwoFormCurvaturePotential g q
              (gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N s q)))
        (gaussianColumnDerivForm (Module.finrank ℝ E : ℝ) e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N s y) q -
            metricTwoFormCurvaturePotential g q
              (gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N s q))) ≤
          A₁ * s ^ 4) →
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (((fun σ y => (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[2])
          (fun q => gaussianColumnDerivForm (Module.finrank ℝ E : ℝ) e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N s y) q -
              metricTwoFormCurvaturePotential g q
                (gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N s q))) q)
        (((fun σ y => (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[2])
          (fun q => gaussianColumnDerivForm (Module.finrank ℝ E : ℝ) e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N s y) q -
              metricTwoFormCurvaturePotential g q
                (gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N s q))) q) ≤
          A₁) →
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ x : M,
      (twoFormMetricData g x).inner
          (twoFormHeatKernel g o t ht x p (α 0 p) -
            gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N t x)
          (twoFormHeatKernel g o t ht x p (α 0 p) -
            gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N t x) ≤
        (C * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
          A₁) * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_twoFormHeatKernel_gaussianColumn_remainder_bound g o
  refine ⟨C, hC, fun p B χ hχ hχp hs e he hE α β N hβ A₁ h0 h2 t ht ht1 x => ?_⟩
  obtain ⟨hF, hΛF⟩ := gaussianColumnResidualForm_L2_bounds_of_pointwise g o
    (Module.finrank ℝ E : ℝ) e he β N A₁ h0 h2
  exact h _ (Real.sqrt_nonneg _) (Module.finrank ℝ E : ℝ) e he β N hF hΛF p (α 0 p) t ht ht1 x
    (tendsto_twoFormHeat_shifted_branch_gaussian_column g o B N χ e hχ hχp hs hE α β hβ
      (gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N)
      (fun s _ y => gaussianColumnForm_apply (Module.finrank ℝ E : ℝ) e he β N s y) t ht x)

end Branch

end IndexTheory.Analysis
