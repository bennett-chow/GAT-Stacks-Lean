import IndexTheory.Analysis.BranchColumnRemainder

/-! # The per-centre column theorem with the raw residual hypothesis, and its diagonal form

The per-centre column theorem `exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound`
is restated with the residual of the Gaussian column in the raw form produced by the
pointwise residual bounds (`IndexTheory.exists_bound_gaussianColumn_heatResidual`):
`R s q = P' s q - L (P s) q` with the explicit time derivative `P' s` of the column
`P s = bundleGaussianPolynomial d e β N s` and `L = rawBundleConnLap - K`.

* `exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound_of_raw_residual`: the
  remainder bound at an arbitrary point `x`.
* `exists_twoFormHeatKernel_branch_diagonal_column_expansion`: the remainder bound on the
  diagonal `x = p`, where the Gaussian column is `(4πt)^(-n/2) Σ_{j ≤ N} t^j β_j p` because
  the energy vanishes at the centre.

In both statements one constant `C` serves all centres, branches, cutoffs and columns, and
the column enters the bound only through the constant `A₁` of its residual bounds. -/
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
private abbrev branchDiagonalTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [branchDiagonalTangentContinuity (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Per-centre column theorem, raw residual form.** There is a constant `C`, depending
only on the metric and the orientation, such that for every centre `p`, every inverse
branch `B` of the exponential map at `p`, every continuous cutoff `χ` with `χ p = 1` whose
support is star-convexly contained in the branch, every smooth energy `e` equal to the
branch energy on the support of `χ`, and all coefficient forms `β j = χ • α j`, `j ≤ N`:
if on `0 < s ≤ 1` the raw residual `R s = P' s - L (P s)` of the Gaussian column is
pointwise `≤ A₁ s⁴` in the squared exterior metric and its second iterate under
`Λ₀ σ = c₀ σ - L σ`, `c₀ = ‖K‖ + 1`, is pointwise `≤ A₁`, then for `0 < t ≤ 1` the
heat-kernel column `K(t, x, p) (α 0 p)` differs from the Gaussian column at `(t, x)` by at
most `C √(2 vol(M) A₁) t` in the fibre metric. The residual hypothesis has the syntactic
form of the conclusion of `IndexTheory.exists_bound_gaussianColumn_heatResidual`. -/
theorem exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound_of_raw_residual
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
      (let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
            metricTwoFormCurvaturePotential g x (σ x)
        let b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := fun k x => β k x
        let R := fun (s : ℝ) (q : M) =>
          ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e q / (2 * s))) •
            ((e q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) -
            L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e b N s) q
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ x - L σ x
        ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M,
          metricExteriorInnerAt g q (R s q) (R s q) ≤ A₁ * s ^ 4 ∧
          metricExteriorInnerAt g q ((Λ₀^[2]) (R s) q) ((Λ₀^[2]) (R s) q) ≤ A₁) →
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ x : M,
      (twoFormMetricData g x).inner
          (twoFormHeatKernel g o t ht x p (α 0 p) -
            gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N t x)
          (twoFormHeatKernel g o t ht x p (α 0 p) -
            gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N t x) ≤
        (C * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
          A₁) * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound g o hEnorm
  refine ⟨C, hC, fun p B χ hχ hχp hs e he hE α β N hβ A₁ hres t ht ht1 x => ?_⟩
  exact h p B χ hχ hχp hs e he hE α β N hβ A₁ (fun s hs01 q => (hres s hs01 q).1)
    (fun s hs01 q => (hres s hs01 q).2) t ht ht1 x

/-- **Per-centre diagonal column expansion.** In the situation of
`exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound_of_raw_residual`, if the
energy vanishes at the centre, then for `0 < t ≤ 1` the heat kernel on the diagonal
`K(t, p, p) (α 0 p)` differs from `(4πt)^(-n/2) Σ_{j ≤ N} t^j β_j p` by at most
`C √(2 vol(M) A₁) t` in the fibre metric at `p`, with the same constant `C` for all
centres, branches, cutoffs and columns. -/
theorem exists_twoFormHeatKernel_branch_diagonal_column_expansion
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (hEnorm : IsMetricNorm g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : M) (B : ExponentialInverseBranch g hEnorm p) (χ : M → ℝ),
      Continuous χ → χ p = 1 →
      (∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
        U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U) →
      ∀ (e : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ e →
      (∀ y ∈ tsupport χ, e y = branchEnergy g B y) → e p = 0 →
      ∀ (α β : ℕ → DifferentialForm I M 2) (N : ℕ),
      (∀ j ≤ N, ∀ y, β j y = χ y • α j y) →
      ∀ (A₁ : ℝ),
      (let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
            metricTwoFormCurvaturePotential g x (σ x)
        let b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ := fun k x => β k x
        let R := fun (s : ℝ) (q : M) =>
          ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
              Real.exp (-e q / (2 * s))) •
            ((e q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
                (∑ k ∈ Finset.range (N + 1), s ^ k • b k q) +
              ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • b k q) -
            L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e b N s) q
        let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ x - L σ x
        ∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M,
          metricExteriorInnerAt g q (R s q) (R s q) ≤ A₁ * s ^ 4 ∧
          metricExteriorInnerAt g q ((Λ₀^[2]) (R s) q) ((Λ₀^[2]) (R s) q) ≤ A₁) →
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      (twoFormMetricData g p).inner
          (twoFormHeatKernel g o t ht p p (α 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • β j p)
          (twoFormHeatKernel g o t ht p p (α 0 p) -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • β j p) ≤
        (C * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
          A₁) * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound_of_raw_residual g o hEnorm
  refine ⟨C, hC, fun p B χ hχ hχp hs e he hE he0 α β N hβ A₁ hres t ht ht1 => ?_⟩
  have hdiag : gaussianColumnForm (Module.finrank ℝ E : ℝ) e he β N t p =
      ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
        ∑ j ∈ Finset.range (N + 1), t ^ j • β j p := by
    change ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
      Real.exp (-e p / (2 * t))) • ∑ j ∈ Finset.range (N + 1), t ^ j • β j p = _
    rw [he0, neg_zero, zero_div, Real.exp_zero, mul_one]
  have h' := h p B χ hχ hχp hs e he hE α β N hβ A₁ hres t ht ht1 p
  rw [hdiag] at h'
  exact h'

end Branch

end IndexTheory.Analysis
