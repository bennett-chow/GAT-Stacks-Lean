import IndexTheory.Analysis.TwoFormHeatUniformColumnExpansion3
import IndexTheory.Analysis.TwoFormHeatDStarColumnRemainder3
import IndexTheory.Analysis.OddSignatureLeadingCoefficient3

/-!
# Small-time bound for the odd signature heat trace, given the subleading coefficient

The `d⋆` heat-column remainder at the centre and its uniformity in the centre give an expansion
of the local trace `tr[(d⋆) K_t(p, p)]` in powers of `t` with leading coefficient zero. Assuming
the vanishing of the next coefficient (an explicit hypothesis `hc₁`), the local trace is
`O(t^{1/2})` uniformly, and the signed heat trace `Σ λ e^{-tλ²}` of the odd signature operator is
`O(t^{1/2})` as `t → 0⁺`.
-/
noncomputable section
open Bundle Manifold DifferentialGeometry

namespace IndexTheory

section DStarBranchColumn
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology BigOperators
namespace Analysis

section Kernel
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

omit [FiniteDimensional ℝ E] [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem c1b_sum_apply (s : Finset ℕ) (f : ℕ → DifferentialForm I M 2) (y : M) :
    (∑ k ∈ s, f k) y = ∑ k ∈ s, f k y := by
  let ev : DifferentialForm I M 2 →+ (TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :=
    { toFun := fun α => α y
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact map_sum ev f s

omit [CompactSpace M] in
/-- `d⋆` at a point depends only on the covariant derivative at that point. -/
theorem dStar3_apply_eq_of_covariantDerivative_eq (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (β₁ β₂ : DifferentialForm I M 2) (x : M)
    (h : ∀ X, (LeviCivita g).alternating 2 (fun y => β₁ y) x X =
      (LeviCivita g).alternating 2 (fun y => β₂ y) x X) :
    dStar3 g o β₁ x = dStar3 g o β₂ x := by
  have hzero : dStar3 g o (β₁ - β₂) x = 0 := by
    apply dStar3_apply_eq_zero_of_covariantDerivative_eq_zero
    intro X
    have hadd := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.add
      (σ := fun y => β₁ y) (σ' := fun y => ((-1 : ℝ) • β₂) y) (x := x) β₁.mdifferentiableAt
      ((-1 : ℝ) • β₂).mdifferentiableAt
    have hsm := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.smul_const
      (σ := fun y => β₂ y) (x := x) (-1 : ℝ) β₂.mdifferentiableAt
    have hfun : (fun y => ((-1 : ℝ) • β₂) y) = (-1 : ℝ) • fun y => β₂ y := rfl
    change (LeviCivita g).alternating 2 ((fun y => β₁ y) + fun y => ((-1 : ℝ) • β₂) y) x X = 0
    rw [hadd, add_apply, hfun, hsm, smul_apply, h X]
    module
  rw [map_sub, DifferentialForm.sub_apply] at hzero
  calc dStar3 g o β₁ x = (dStar3 g o β₁ x + (-1 : ℝ) • dStar3 g o β₂ x) + dStar3 g o β₂ x := by
        module
    _ = dStar3 g o β₂ x := by rw [hzero, zero_add]

omit [CompactSpace M] in
/-- **`d⋆` of a Gaussian column at its centre.** If the energy vanishes to first order at `p`,
(here: `e ≥ 0` with `e p = 0`), `d⋆` of the Gaussian column at `p` is the Gaussian normalisation times the polynomial in `t`
of `d⋆` of the coefficient forms at `p`. -/
theorem dStar3_gaussianColumnForm3_centre (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (p : M) (d : ℝ) (e : M → ℝ)
    (he : ContMDiff I 𝓘(ℝ, ℝ) ∞ e) (he0 : ∀ y, 0 ≤ e y) (hep0 : e p = 0)
    (β : ℕ → DifferentialForm I M 2) (N : ℕ) (t : ℝ) :
    dStar3 g o (gaussianColumnForm3 d e he β N t) p =
      ((4 * Real.pi * t) ^ (-d / 2)) •
        ∑ j ∈ Finset.range (N + 1), t ^ j • dStar3 g o (β j) p := by
  let C : ℝ := (4 * Real.pi * t) ^ (-d / 2)
  let w : M → ℝ := fun y => C * Real.exp (-e y / (2 * t))
  let γ : DifferentialForm I M 2 := ∑ j ∈ Finset.range (N + 1), t ^ j • β j
  have hγ : ∀ y, γ y = ∑ j ∈ Finset.range (N + 1), t ^ j • β j y := by
    intro y
    rw [c1b_sum_apply]
    rfl
  have hfun : (fun y => gaussianColumnForm3 d e he β N t y) = w • (fun y => γ y) := by
    funext y
    simp only [gaussianColumnForm_apply3, Pi.smul_apply', hγ]
    rfl
  have hem : MDifferentiableAt I 𝓘(ℝ, ℝ) e p := he.contMDiffAt.mdifferentiableAt (by simp)
  have hm0 : mfderiv I 𝓘(ℝ, ℝ) e p = 0 :=
    DifferentialGeometry.Geometry.Operator.mfderiv_eq_zero_at_spatial_min_of_isInteriorPoint
      (Filter.Eventually.of_forall fun y => by rw [hep0]; exact he0 y)
      BoundarylessManifold.isInteriorPoint hem
  have hF : DifferentiableAt ℝ (fun r : ℝ => C * Real.exp (-r / (2 * t))) (e p) := by
    fun_prop
  have hc := hF.hasFDerivAt.hasMFDerivAt.comp p (hm0 ▸ hem.hasMFDerivAt)
  have hw : MDifferentiableAt I 𝓘(ℝ, ℝ) w p := hc.mdifferentiableAt
  have hwd : mvfderiv I w p = 0 := by
    have hmw : mfderiv I 𝓘(ℝ, ℝ) w p = 0 := by
      rw [show w = (fun r : ℝ => C * Real.exp (-r / (2 * t))) ∘ e from rfl, hc.mfderiv]
      exact ContinuousLinearMap.comp_zero _
    ext X
    simp only [mvfderiv, hmw, ContinuousLinearMap.comp_zero, zero_apply]
  have hwp : w p = C := by
    change C * Real.exp (-e p / (2 * t)) = C
    rw [hep0, neg_zero, zero_div, Real.exp_zero, mul_one]
  have hcov : ∀ X, (LeviCivita g).alternating 2
      (fun y => gaussianColumnForm3 d e he β N t y) p X =
      (LeviCivita g).alternating 2 (fun y => (C • γ) y) p X := by
    intro X
    have hl := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.leibniz
      (s := Set.univ) γ.mdifferentiableAt hw
    have hs := ((LeviCivita g).alternating 2).isCovariantDerivativeOn.smul_const
      (σ := fun y => γ y) (x := p) C γ.mdifferentiableAt
    rw [hfun, hl]
    change _ = (LeviCivita g).alternating 2 (C • fun y => γ y) p X
    rw [hs, hwp]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, hwd, zero_apply,
      zero_smul, add_zero]
  rw [dStar3_apply_eq_of_covariantDerivative_eq g o _ _ p hcov, map_smul,
    DifferentialForm.smul_apply, map_sum, c1b_sum_apply]
  simp only [map_smul, DifferentialForm.smul_apply]
  rfl

omit [CompactSpace M] [I.Boundaryless] [T2Space M] in
private theorem c1b_ext_sum_left (g : SmoothRiemannianMetric I M) (y : M) (s : Finset ℕ)
    (f : ℕ → TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) (γ : TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ) :
    metricExteriorInnerAt g y (∑ k ∈ s, f k) γ = ∑ k ∈ s, metricExteriorInnerAt g y (f k) γ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, metricExteriorInnerAt_add_left, ih, Finset.sum_insert ha]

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
private abbrev c1bTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [c1bTangentContinuity (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space (TangentBundle I M)] in
private theorem c1b_branch_form_eq
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (N : ℕ) (χ e : M → ℝ)
    (he : ∀ y ∈ tsupport χ, e y = branchEnergy g B y)
    (α β : ℕ → DifferentialForm I M 2) (hβ : ∀ j ≤ N, ∀ y, β j y = χ y • α j y)
    (s : ℝ) (y : M) :
    bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) N s y =
      (χ y * ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g B y / (2 * s)))) •
        ∑ j ∈ Finset.range (N + 1), s ^ j • α j y := by
  have hsum : ∑ k ∈ Finset.range (N + 1), s ^ k • β k y =
      χ y • ∑ k ∈ Finset.range (N + 1), s ^ k • α k y := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [hβ k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) y, smul_comm]
  change ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-e y / (2 * s))) • ∑ k ∈ Finset.range (N + 1), s ^ k • β k y = _
  rw [hsum]
  by_cases hy : y ∈ tsupport χ
  · rw [he y hy, smul_smul]
    congr 1
    ring
  · simp only [image_eq_zero_of_notMem_tsupport hy, zero_smul, smul_zero, zero_mul]

/-- **Weak convergence of a branch Gaussian column to the point mass** against every smooth
test two-form. -/
theorem tendsto_integral_metricExteriorInnerAt_branch_gaussian_column3
    (g : SmoothRiemannianMetric I M)
    {hEnorm : IsMetricNorm g} {p : M} (B : ExponentialInverseBranch g hEnorm p) (N : ℕ)
    (χ e : M → ℝ) (hχ : Continuous χ) (hχp : χ p = 1)
    (hs : ∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
      U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U)
    (he : ∀ y ∈ tsupport χ, e y = branchEnergy g B y)
    (α β : ℕ → DifferentialForm I M 2) (hβ : ∀ j ≤ N, ∀ y, β j y = χ y • α j y)
    (P : ℝ → DifferentialForm I M 2)
    (hP : ∀ s, 0 < s → ∀ y, P s y =
      bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) N s y)
    (ψ : DifferentialForm I M 2) :
    Tendsto (fun ε => ∫ y, metricExteriorInnerAt g y (ψ y) (P ε y)
      ∂riemannianVolumeMeasure (I := I) (M := M) g) (𝓝[>] 0)
      (𝓝 (metricExteriorInnerAt g p (ψ p) (α 0 p))) := by
  have hlim := tendsto_integral_branch_gaussian_smul_polynomial3 B N χ
    (fun j y => metricExteriorInnerAt g y (α j y) (ψ y)) hχ
    (HasCompactSupport.of_compactSpace χ) hχp hs
    (fun j _ => (contMDiff_metricExteriorInnerAt g (α j) ψ).continuous)
  rw [metricExteriorInnerAt_symm g p (ψ p)]
  apply hlim.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs0
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  dsimp only
  rw [metricExteriorInnerAt_symm g y (ψ y), hP s hs0 y, c1b_branch_form_eq B N χ e he α β hβ s y,
    metricExteriorInnerAt_smul_left, c1b_ext_sum_left]
  simp only [metricExteriorInnerAt_smul_left, smul_eq_mul]

/-- **Per-centre `d⋆` column theorem in branch form.** In the situation of
`exists_twoFormHeatKernel_branch_gaussianColumn_remainder_bound3`, `d⋆` of the heat-kernel
column `K(t, ·, p)(α 0 p)` at `x` differs from `d⋆` of the Gaussian column at `x` by at most
`C √(2 vol(M) A₁) t`, with `C` depending only on the metric and the orientation. -/
theorem exists_twoFormHeatKernel_branch_dStar_gaussianColumn_remainder_bound3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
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
        (gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s y) q -
            metricTwoFormCurvaturePotential g q
              (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s q)))
        (gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β N s q -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (fun y => gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s y) q -
            metricTwoFormCurvaturePotential g q
              (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s q))) ≤
          A₁ * s ^ 4) →
      (∀ s ∈ Set.Ioc (0 : ℝ) 1, ∀ q : M, metricExteriorInnerAt g q
        (((fun σ y => (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[2])
          (fun q => gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s y) q -
              metricTwoFormCurvaturePotential g q
                (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s q))) q)
        (((fun σ y => (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ y -
          (rawBundleConnLap g ((LeviCivita g).alternating 2) σ y -
            metricTwoFormCurvaturePotential g y (σ y)))^[2])
          (fun q => gaussianColumnDerivForm3 (Module.finrank ℝ E : ℝ) e he β N s q -
            (rawBundleConnLap g ((LeviCivita g).alternating 2)
                (fun y => gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s y) q -
              metricTwoFormCurvaturePotential g q
                (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s q))) q) ≤
          A₁) →
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ x : M,
      (twoFormMetricData g x).inner
          (dStar3 g o (twoFormHeatColumn3 g o t ht p (α 0 p)) x -
            dStar3 g o (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N t) x)
          (dStar3 g o (twoFormHeatColumn3 g o t ht p (α 0 p)) x -
            dStar3 g o (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N t) x) ≤
        (C * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
          A₁) * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ := exists_twoFormHeat_dStar_column_remainder_bound3 g o
  refine ⟨C, hC, fun p B χ hχ hχp hs e he hE α β N hβ A₁ h0 h2 t ht ht1 x => ?_⟩
  obtain ⟨hF, hΛF⟩ := gaussianColumnResidualForm_L2_bounds_of_pointwise3 g o
    (Module.finrank ℝ E : ℝ) e he β N A₁ h0 h2
  have hP : ∀ s, 0 < s → ∀ y, gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N s y =
      bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) e (fun j y => β j y) N s y :=
    fun s _ y => gaussianColumnForm_apply3 (Module.finrank ℝ E : ℝ) e he β N s y
  exact h _ (Real.sqrt_nonneg _) (gaussianColumnForm3 (Module.finrank ℝ E : ℝ) e he β N)
    (gaussianColumnResidualForm3 g o (Module.finrank ℝ E : ℝ) e he β N) t ht ht1
    (fun s hs => hasDerivAt_smoothFormToAlternatingL2_gaussianColumnForm_sub_hodge3 g o
      (Module.finrank ℝ E : ℝ) e he β N hs.1)
    (fun s hs => hF s ⟨hs.1, hs.2.le.trans ht1⟩)
    (fun s hs => hΛF s ⟨hs.1, hs.2.le.trans ht1⟩)
    (continuousWithinAt_smoothFormToAlternatingL2_shiftedHodge_sq_gaussianColumnForm3 g o
      (Module.finrank ℝ E : ℝ) e he β N ht)
    x _ (fun w => tendsto_inner_dStar3_shifted_column_of_weak3 g o _ p (α 0 p)
      (tendsto_integral_metricExteriorInnerAt_branch_gaussian_column3 g B N χ e hχ hχp hs hE
        α β hβ _ hP)
      (exists_eventually_integral_fiberNorm_branch_gaussian_column_le3 g B N χ e hχ hχp hs hE
        α β hβ _ hP) t ht x w)

end Branch

end Analysis

end DStarBranchColumn

section DStarUniformColumn
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Analysis.HeatEquation
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.NormalCoordinates
open scoped Manifold ContDiff Topology BigOperators
namespace Analysis
section Uniform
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
private abbrev c1uTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [c1uTangentContinuity (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- **Per-centre diagonal expansion from raw residual bounds.** The per-centre column theorem
evaluated at the centre, with the residual bounds in the raw form produced by the residual
bound theorems, for coefficient sections `b k` which are the values of the forms `β k`. -/
private theorem c1u_centre
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hEnorm : IsMetricNorm g) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (p : M) (B : ExponentialInverseBranch g hEnorm p) (χ : M → ℝ),
      Continuous χ → χ p = 1 →
      (∀ q ∈ tsupport χ, ∃ U : Set E, IsOpen U ∧ StarConvex ℝ 0 U ∧
        U ⊆ B.hom.source ∧ q ∈ B.dom ∩ B.inv ⁻¹' U) →
      ∀ (e : M → ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ e →
      (∀ y ∈ tsupport χ, e y = branchEnergy g B y) → e p = 0 → (∀ q, 0 ≤ e q) →
      ∀ (α β : ℕ → DifferentialForm I M 2) (N : ℕ),
      (∀ j ≤ N, ∀ y, β j y = χ y • α j y) →
      ∀ (b : ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ), (∀ k x, β k x = b k x) →
      ∀ (A₁ : ℝ),
      (let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
          rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
            metricTwoFormCurvaturePotential g x (σ x)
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
          (dStar3 g o (twoFormHeatColumn3 g o t ht p (α 0 p)) p -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • dStar3 g o (β j) p)
          (dStar3 g o (twoFormHeatColumn3 g o t ht p (α 0 p)) p -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • dStar3 g o (β j) p) ≤
        (C₀ * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
          A₁) * t) ^ 2 := by
  obtain ⟨C, hC, h⟩ :=
    exists_twoFormHeatKernel_branch_dStar_gaussianColumn_remainder_bound3 g o hEnorm
  refine ⟨C, hC, fun p B χ hχ hχp hs e he hE hep he0 α β N hβ b hb A₁ hA t ht ht1 => ?_⟩
  have hbeq : b = fun k x => β k x := funext fun k => funext fun x => (hb k x).symm
  subst hbeq
  have hk := h p B χ hχ hχp hs e he hE α β N hβ A₁ (fun s hs q => (hA s hs q).1)
    (fun s hs q => (hA s hs q).2) t ht ht1 p
  rw [dStar3_gaussianColumnForm3_centre g o p _ e he he0 hep β N t] at hk
  exact hk

/-- The centre-uniform expansion, with the residual bound over a compact parameter family
as a hypothesis. -/
private theorem c1u_uniform_of_parameter_bound
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          metricTwoFormCurvaturePotential g z.2
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (C z.1 a N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (C z.1 a N z.2)))
    (N : ℕ)
    (hRPB : ∀ (Q₀ : Set (M × (E [⋀^Fin 2]→L[ℝ] ℝ))), IsOpen Q₀ →
      ∀ (e : M × (E [⋀^Fin 2]→L[ℝ] ℝ) → M → ℝ),
      ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
        (Function.uncurry e) (Q₀ ×ˢ (univ : Set M)) →
      ∀ (β : M × (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ),
      (∀ j ≤ N, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, β z.1 j z.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
        (Q₀ ×ˢ (univ : Set M))) →
      ∀ (KQ : Set (M × (E [⋀^Fin 2]→L[ℝ] ℝ))), IsCompact KQ → KQ ⊆ Q₀ →
      (∀ ζ ∈ KQ, ∀ q, 0 ≤ e ζ q) →
      ∀ (W K₁ K₂ : Set ((M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M)), IsOpen W → IsClosed K₁ →
      K₁ ⊆ W → IsClosed K₂ → KQ ×ˢ (univ : Set M) ⊆ K₁ ∪ K₂ →
      ∀ (c₀ : ℝ), 0 < c₀ → (∀ z ∈ K₂, z.1 ∈ KQ → c₀ ≤ e z.1 z.2) →
      let L := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
        rawBundleConnLap g ((LeviCivita g).alternating 2) σ x -
          metricTwoFormCurvaturePotential g x (σ x)
      let R := fun (ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ)) (s : ℝ) (q : M) =>
        ((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
            Real.exp (-e ζ q / (2 * s))) •
          ((e ζ q / (2 * s ^ 2) - (Module.finrank ℝ E : ℝ) / (2 * s)) •
              (∑ k ∈ Finset.range (N + 1), s ^ k • β ζ k q) +
            ∑ k ∈ Finset.range (N + 1), ((k : ℝ) * s ^ (k - 1)) • β ζ k q) -
          L (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (e ζ) (β ζ) N s) q
      let Λ₀ := fun (σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (x : M) =>
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) • σ x - L σ x
      (∀ z ∈ W, ∀ s : ℝ, 0 < s → R z.1 s z.2 =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-e z.1 z.2 / (2 * s))) * s ^ N) • L (β z.1 N) z.2) →
      ∃ A ≥ 0, ∀ ζ ∈ KQ, ∀ s ∈ Ioc (0 : ℝ) 1, ∀ q : M,
        metricExteriorInnerAt g q (R ζ s q) (R ζ s q) ≤ A * s ^ 4 ∧
        metricExteriorInnerAt g q ((Λ₀^[2]) (R ζ s) q) ((Λ₀^[2]) (R ζ s) q) ≤ A) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      ∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ U, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
        ∃ β : ℕ → DifferentialForm I M 2, (∀ j, ∀ᶠ y in 𝓝 p, β j y = C p a j y) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (dStar3 g o (twoFormHeatColumn3 g o t ht p (C p a 0 p)) p -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • dStar3 g o (β j) p)
          (dStar3 g o (twoFormHeatColumn3 g o t ht p (C p a 0 p)) p -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • dStar3 g o (β j) p) ≤ (A * t) ^ 2 := by
  obtain ⟨C₀, hC₀, hcol⟩ := c1u_centre g o hEnorm
  obtain ⟨U, hU, hcU, hUc, -, χ, hχ, hχc, hχ1, -, hstar, hχD, U', e, hU', hUU', he, he0,
    hediag, heχ, W, K₁, K₂, c₀, hW, hK₁, hK₁W, hK₂, hcover, hdiagK, hc₀, hgap, hWD⟩ :=
    exists_jointGaussianColumnData B hD hcD
  obtain ⟨V, hV, hKV, -, hsm, α, β, hα, hβ⟩ :=
    exists_jointCutoffCoefficientForms hD C hC hχ hχc hUc hχD
  have hπ : ContMDiff ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) (I.prod I) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) :=
    contMDiff_fst.fst.prodMk contMDiff_snd
  have hslice : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ), ∀ j ≤ N,
      ContMDiffAt I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun q => (⟨q, C z.1 a j q⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))) z.2 := by
    intro z hz a j _
    have hι : ContMDiff I ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) ∞
        (fun q : M => ((z.1, a), q)) := contMDiff_const.prodMk contMDiff_id
    have hg : ContMDiffAt ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
        (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
        (fun w : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨w.2, C w.1.1 w.1.2 j w.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
        ((z.1, a), z.2) :=
      (hC j).contMDiffAt ((hD.preimage hπ.continuous).mem_nhds
        (show ((z.1, a), z.2) ∈
          (fun w : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (w.1.1, w.2)) ⁻¹' D from hz))
    exact ContMDiffAt.comp (f := fun q : M => ((z.1, a), q)) z.2 hg hι.contMDiffAt
  have hresW := jointGaussianColumn_cutoff_rawResidual B hDB C (Module.finrank ℝ E : ℝ) N
    hslice (fun z hz a s hs => hR z hz a N s hs) hWD
  have hd : (Module.finrank ℝ E : ℝ) ≤ 4 := by
    rw [o.dimension_eq]
    norm_num
  refine ⟨U, hU, hcU, hUc, fun p hp => (hWD (p, p) (hK₁W (hdiagK p hp))).1, fun r => ?_⟩
  have heQ : ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry (fun ζ : M × (E [⋀^Fin 2]→L[ℝ] ℝ) => e ζ.1))
      (((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    he.comp hπ.contMDiffOn (fun z hz => ⟨hz.1.1.2, mem_univ _⟩)
  have hβQ : ∀ j ≤ N, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, χ z.2 ^ 2 • C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)))
      (((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ))) ×ˢ (univ : Set M)) :=
    fun j _ => (hsm 1 j).mono (fun z hz => ⟨⟨hz.1.1.1, mem_univ _⟩, mem_univ _⟩)
  obtain ⟨A₁, -, hbd⟩ := hRPB ((V ∩ U') ×ˢ (univ : Set (E [⋀^Fin 2]→L[ℝ] ℝ)))
    ((hV.inter hU').prod isOpen_univ) (fun ζ => e ζ.1) heQ
    (fun ζ k q => χ q ^ 2 • C ζ.1 ζ.2 k q) hβQ
    (closure U ×ˢ Metric.closedBall (0 : E [⋀^Fin 2]→L[ℝ] ℝ) r)
    (hUc.prod (isCompact_closedBall 0 r))
    (fun ζ hζ => ⟨⟨hKV hζ.1, hUU' hζ.1⟩, mem_univ _⟩)
    (fun ζ hζ q => he0 ζ.1 (hUU' hζ.1) q)
    ((fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' W)
    ((fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₁)
    ((fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (z.1.1, z.2)) ⁻¹' K₂)
    (hW.preimage hπ.continuous) (hK₁.preimage hπ.continuous) (preimage_mono hK₁W)
    (hK₂.preimage hπ.continuous)
    (fun z hz => hcover (show (z.1.1, z.2) ∈ closure U ×ˢ (univ : Set M) from
      ⟨hz.1.1, mem_univ _⟩))
    c₀ hc₀ (fun z hz hzK => hgap (z.1.1, z.2) hz hzK.1)
    (fun z hz s hs => hresW (z.1.1, z.2) hz z.1.2 s hs)
  refine ⟨C₀ * Real.sqrt (2 * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ *
    A₁), mul_nonneg hC₀ (Real.sqrt_nonneg _), fun p hp a ha => ?_⟩
  have hpc : p ∈ closure U := subset_closure hp
  have hpV : p ∈ V := hKV hpc
  have hχp : χ p = 1 := (hχ1 p hpc).self_of_nhds
  have hep : ContMDiff I 𝓘(ℝ, ℝ) ∞ (e p) := by
    have hι : ContMDiff I (I.prod I) ∞ (fun q : M => (p, q)) :=
      contMDiff_const.prodMk contMDiff_id
    exact contMDiffOn_univ.mp
      (he.comp hι.contMDiffOn (fun q _ => ⟨hUU' hpc, mem_univ q⟩))
  refine ⟨β p a, fun j => ?_, fun t ht ht1 => ?_⟩
  · filter_upwards [hχ1 p hpc] with y hy
    rw [hβ p hpV a j y]
    simp only [hy, Pi.one_apply, one_pow, one_smul]
  have h := hcol p (B.fixed p) χ hχ.continuous hχp (hstar p hpc) (e p) hep (heχ p hpc)
    (hediag p hpc) (he0 p (hUU' hpc)) (α p a) (β p a) N
    (fun j _ y => by rw [hβ p hpV a j y, hα p hpV a j y, smul_smul, pow_two])
    (fun k q => χ q ^ 2 • C p a k q) (fun k x => hβ p hpV a k x) A₁
    (hbd (p, a) ⟨hpc, mem_closedBall_zero_iff.mpr ha⟩) t ht ht1
  have h0 : α p a 0 p = C p a 0 p := by
    rw [hα p hpV a 0 p, hχp, one_smul]
  rw [h0] at h
  exact h

/-- **Centre-uniform diagonal `d⋆` column expansion of the two-form heat kernel.** In the
setting of `exists_uniform_twoFormHeatKernel_diagonal_column_expansion3`, for every centre
`p ∈ U` and input `‖a‖ ≤ r` there are global coefficient forms `β j` with the germs of
`C p a j` at `p` such that `|(d⋆ K(t, ·, p)(C p a 0 p))(p) - (4πt)^(-n/2) Σ_{j ≤ N} t^j (d⋆β j)(p)|
≤ A t` for `0 < t ≤ 1`, with one constant `A` for all such `p` and `a`. The original statement
follows: **Centre-uniform diagonal column expansion of the two-form heat kernel.** Let `B` be a
diagonal inverse branch of the exponential map near `(c, c)`, `D ∋ (c, c)` an open set of pairs
inside the domain of `B`, and `C p a j` a family of two-form coefficient sections, jointly smooth
in `((p, a), q)` for `(p, q) ∈ D`, whose uncut Gaussian polynomial of every order with the
branch energy of `B.fixed p` has exactly its last source `-(4πs)^(-n/2) exp(-E/(2s)) s^N L (C p a N)`
as heat residual on `D`. Then for `N ≥ 6` there is an open neighbourhood `U` of `c` with compact
closure, with `(p, p) ∈ D` for `p ∈ closure U`, such that for every radius `r` there is one
constant `A` with `|K(t, p, p) (C p a 0 p) - (4πt)^(-n/2) Σ_{j ≤ N} t^j C p a j p| ≤ A t` in the
fibre metric at `p`, for all centres `p ∈ U`, all inputs `‖a‖ ≤ r` and all `0 < t ≤ 1`. -/
theorem exists_uniform_dStar_twoFormHeatKernel_diagonal_column_expansion3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (hEnorm : IsMetricNorm g)
    {c : M} (B : DiagonalInverseBranch g hEnorm c)
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    (hC : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M => (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
        TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hR : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial (Module.finrank ℝ E : ℝ)
          (branchEnergy g (B.fixed z.1)) (fun j => C z.1 a j) N r z.2) s -
        (rawBundleConnLap g ((LeviCivita g).alternating 2)
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s) z.2 -
          metricTwoFormCurvaturePotential g z.2
            (bundleGaussianPolynomial (Module.finrank ℝ E : ℝ) (branchEnergy g (B.fixed z.1))
              (fun j => C z.1 a j) N s z.2)) =
        (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (C z.1 a N) z.2 -
            metricTwoFormCurvaturePotential g z.2 (C z.1 a N z.2)))
    (N : ℕ) (hN : 6 ≤ N) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ IsCompact (closure U) ∧ (∀ p ∈ closure U, (p, p) ∈ D) ∧
      ∀ r : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ U, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ, ‖a‖ ≤ r →
        ∃ β : ℕ → DifferentialForm I M 2, (∀ j, ∀ᶠ y in 𝓝 p, β j y = C p a j y) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (dStar3 g o (twoFormHeatColumn3 g o t ht p (C p a 0 p)) p -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • dStar3 g o (β j) p)
          (dStar3 g o (twoFormHeatColumn3 g o t ht p (C p a 0 p)) p -
            ((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
              ∑ j ∈ Finset.range (N + 1), t ^ j • dStar3 g o (β j) p) ≤ (A * t) ^ 2 := by
  have hd : (Module.finrank ℝ E : ℝ) ≤ 4 := by
    rw [o.dimension_eq]
    norm_num
  exact c1u_uniform_of_parameter_bound g o hEnorm B hD hcD hDB C hC hR N
    (fun _ hQ₀ _ he _ hβ _ hKQ hKQ₀ he0 _ _ _ hW hK₁ hK₁W hK₂ hcover _ hc₀ hgap =>
      exists_bound_gaussianColumn_heatResidual_parameter
        (Q := M × (E [⋀^Fin 2]→L[ℝ] ℝ)) (IQ := I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) g hQ₀ he hβ
        hKQ hKQ₀ he0 hW hK₁ hK₁W hK₂ hcover hc₀ hgap (d := (Module.finrank ℝ E : ℝ)) hd hN
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1))

end Uniform

end Analysis

end DStarUniformColumn
section DStarRadialColumn
open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open DifferentialGeometry.Geometry.Riemannian.Variation
open DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff Topology

namespace Analysis

section JointPackage
variable {E : Type*} [normE : NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]

private instance columnTangentFiberBundle_c1r : FiberBundle E (TangentSpace I : M → Type _) :=
  TangentSpace.fiberBundle (I := I) (M := M)

private instance columnTangentVectorBundle_c1r : VectorBundle ℝ E (TangentSpace I : M → Type _) :=
  TangentSpace.vectorBundle (I := I) (M := M)

private instance columnTangentSmoothVectorBundle_c1r :
    ContMDiffVectorBundle ∞ E (TangentSpace I : M → Type _) I := by
  have h : IsManifold I ∞ M := inferInstance
  have : IsManifold I (∞ + 1) M := h
  exact TangentBundle.contMDiffVectorBundle (I := I) (M := M)

private local instance columnModelFormFinite (k : ℕ) :
    FiniteDimensional ℝ (E [⋀^Fin k]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := k)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

private local instance columnModelFormTotalSpace (k : ℕ) :
    TopologicalSpace (TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
      (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ))) :=
  Trivial.topologicalSpace M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance columnModelFormFiberBundle (k : ℕ) :
    FiberBundle (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.fiberBundle M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance columnModelFormVectorBundle (k : ℕ) :
    VectorBundle ℝ (E [⋀^Fin k]→L[ℝ] ℝ) (Trivial M (E [⋀^Fin k]→L[ℝ] ℝ)) :=
  Trivial.vectorBundle ℝ M (E [⋀^Fin k]→L[ℝ] ℝ)

private local instance columnCompleteModel : CompleteSpace E := FiniteDimensional.complete ℝ E

private abbrev actualCov_c1r (g : SmoothRiemannianMetric I M) := (LeviCivita g).alternating 2
private abbrev actualPotential_c1r (g : SmoothRiemannianMetric I M) :=
  metricTwoFormCurvaturePotential g

/-- The finite Gaussian polynomial of two-form sections, with the model norm on the fibres. -/
private abbrev gaussPolyE_c1r (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) :
    ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  bundleGaussianPolynomial d en A N s

/-- The exact last-source residual identity of a finite two-form Gaussian polynomial at a
point and a time, with the model norm on the fibres. -/
private def ResidualE_c1r (g : SmoothRiemannianMetric I M) (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M) : Prop :=
  deriv (fun r => bundleGaussianPolynomial d en A N r q) s -
      (rawBundleConnLap g ((LeviCivita g).alternating 2) (bundleGaussianPolynomial d en A N s) q -
        metricTwoFormCurvaturePotential g q (bundleGaussianPolynomial d en A N s q)) =
    (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
      (rawBundleConnLap g ((LeviCivita g).alternating 2) (A N) q -
        metricTwoFormCurvaturePotential g q (A N q))

attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- The joint coefficients of the common branch, as a family in the centre. -/
private abbrev jointC_c1r (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _))) [MemTrivializationAtlas e]
    (T : M → ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (p : M) (a : E [⋀^Fin 2]→L[ℝ] ℝ) (n : ℕ) : ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ :=
  bundleHeatCoefficientInCoordinates (F := E [⋀^Fin 2]→L[ℝ] ℝ)
    (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
    g (actualCov_c1r g) (actualPotential_c1r g)
    (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v))
    (fun q => (e (B.inv (p, q))).2)
    (fun v => paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) v /
      paramDensity g (fun v => expMapIntrinsic g hEnorm p (e.symmL ℝ p v)) 0)
    (T p) a n

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
  [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)] [PseudoEMetricSpace M]
  [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem gaussPoly_eq_gaussPolyE_c1r (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) :
    bundleGaussianPolynomial (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)
      d en A N = gaussPolyE_c1r d en A N := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [SigmaCompactSpace M]
  [T2Space (TangentBundle I M)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)] in
private theorem residualE_of_raw_c1r (g : SmoothRiemannianMetric I M) (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M)
    (h : deriv (fun r => bundleGaussianPolynomial
          (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) d en A N r q) s -
        (rawBundleConnLap g (actualCov_c1r g) (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) d en A N s) q -
          actualPotential_c1r g q (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) d en A N s q)) =
      (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
        (rawBundleConnLap g (actualCov_c1r g) (A N) q - actualPotential_c1r g q (A N q))) :
    ResidualE_c1r g d en A N s q := by
  rw [gaussPoly_eq_gaussPolyE_c1r] at h
  exact h

/-- From the clauses of the joint residual package: on a smaller open neighbourhood of
`(c, c)` the joint coefficients form an abstract jointly smooth family with the exact uncut
residual and with the actual radial coefficients as centre values. -/
private theorem exists_abstract_joint_coefficients_c1r
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) {c : M}
    (B : DiagonalInverseBranch g hEnorm c)
    (e : Bundle.Trivialization E (π E (TangentSpace I : M → Type _)))
    [MemTrivializationAtlas e] (hce : c ∈ e.baseSet)
    (f : Bundle.Trivialization (E [⋀^Fin 2]→L[ℝ] ℝ)
      (π (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)))
    [MemTrivializationAtlas f]
    {D : Set (M × M)} (hD : IsOpen D) (hcD : (c, c) ∈ D) (hDB : D ⊆ B.dom)
    (hDf : ∀ z ∈ D, z.1 ∈ f.baseSet)
    (T : M → ∀ q : M, (E [⋀^Fin 2]→L[ℝ] ℝ) ≃L[ℝ] (TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ))
    (hgerm : ∀ p : M, (p, p) ∈ D → ∀ᶠ q in 𝓝 p, ∀ a : E [⋀^Fin 2]→L[ℝ] ℝ,
      T p q a = radialTransportAlternatingSection g p (f.symmL ℝ p a) q)
    (hsm : ∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
      (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
        (⟨z.2, jointC_c1r g hEnorm B e T z.1.1 z.1.2 j z.2⟩ :
          TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
      {z | (z.1.1, z.2) ∈ D})
    (hres : ∀ z ∈ D, ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
      deriv (fun r => bundleGaussianPolynomial
          (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (Module.finrank ℝ E)
          (branchEnergy g (B.fixed z.1)) (jointC_c1r g hEnorm B e T z.1 a) N r z.2) s -
        (rawBundleConnLap g (actualCov_c1r g) (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (Module.finrank ℝ E)
            (branchEnergy g (B.fixed z.1)) (jointC_c1r g hEnorm B e T z.1 a) N s) z.2 -
          actualPotential_c1r g z.2 (bundleGaussianPolynomial
            (V := fun q : M => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (Module.finrank ℝ E)
            (branchEnergy g (B.fixed z.1)) (jointC_c1r g hEnorm B e T z.1 a) N s z.2)) =
      (-((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-branchEnergy g (B.fixed z.1) z.2 / (2 * s))) * s ^ N) •
        (rawBundleConnLap g (actualCov_c1r g) (jointC_c1r g hEnorm B e T z.1 a N) z.2 -
          actualPotential_c1r g z.2 (jointC_c1r g hEnorm B e T z.1 a N z.2))) :
    ∃ D' : Set (M × M), IsOpen D' ∧ (c, c) ∈ D' ∧ D' ⊆ B.dom ∧
      (∀ z ∈ D', z.1 ∈ f.baseSet) ∧
      ∃ C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
            (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
              TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
          {z | (z.1.1, z.2) ∈ D'}) ∧
        (∀ z ∈ D', ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
          ResidualE_c1r g (Module.finrank ℝ E) (branchEnergy g (B.fixed z.1)) (C z.1 a) N s z.2) ∧
        (∀ p : M, (p, p) ∈ D' → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
          ∀ᶠ y in 𝓝 p, C p a j y = radialHeatCoefficientSection g p j (f.symmL ℝ p a) y) := by
  let Z : Set M := (zeroSection E (TangentSpace I)) ⁻¹' B.hom.source
  have hZ : IsOpen Z := B.hom.open_source.preimage
    (Bundle.contMDiff_zeroSection (IB := I) (F := E) (n := ∞) ℝ (TangentSpace I)).continuous
  have hcZ : c ∈ Z := B.zero_mem
  let D' : Set (M × M) := D ∩ ((Z ∩ e.baseSet) ×ˢ univ)
  have hD' : IsOpen D' := hD.inter ((hZ.inter e.open_baseSet).prod isOpen_univ)
  refine ⟨D', hD', ⟨hcD, ⟨hcZ, hce⟩, mem_univ _⟩, fun z hz => hDB hz.1,
    fun z hz => hDf z hz.1, jointC_c1r g hEnorm B e T, fun j => (hsm j).mono fun z hz => hz.1,
    ?_, ?_⟩
  · intro z hz a N s hs
    exact residualE_of_raw_c1r g _ _ _ N s z.2 (hres z hz.1 a N s hs)
  · intro p hp a j
    have hp0 : (0 : E) ∈ (B.fixed p).hom.source := hp.2.1.1
    exact (IndexTheory.bundleHeatCoefficientInCoordinates_diagonalBranch_eventuallyEq (p := p) g
      hEnorm B e f hp.2.1.2 (hDf (p, p) hp.1) hp0 (T p) (hgerm p hp.1) a j)

/-- The abstract family for the actual joint coefficients of the standard diagonal branch,
the tangent trivialization and the two-form trivialization at the base point. -/
private theorem exists_abstract_actual_joint_coefficients_c1r
    (g : SmoothRiemannianMetric I M) (hEnorm : IsMetricNorm g) (c : M) :
    ∃ D' : Set (M × M), IsOpen D' ∧ (c, c) ∈ D' ∧
      D' ⊆ (standardDiagonalInverseBranch g hEnorm c).dom ∧
      (∀ z ∈ D', z.1 ∈ (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) c).baseSet) ∧
      ∃ C : M → (E [⋀^Fin 2]→L[ℝ] ℝ) → ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ,
        (∀ j : ℕ, ContMDiffOn ((I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)).prod I)
          (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
          (fun z : (M × (E [⋀^Fin 2]→L[ℝ] ℝ)) × M =>
            (⟨z.2, C z.1.1 z.1.2 j z.2⟩ :
              TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ) (fun q => TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ)))
          {z | (z.1.1, z.2) ∈ D'}) ∧
        (∀ z ∈ D', ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ), 0 < s →
          ResidualE_c1r g (Module.finrank ℝ E)
            (branchEnergy g ((standardDiagonalInverseBranch g hEnorm c).fixed z.1))
            (C z.1 a) N s z.2) ∧
        (∀ p : M, (p, p) ∈ D' → ∀ (a : E [⋀^Fin 2]→L[ℝ] ℝ) (j : ℕ),
          ∀ᶠ y in 𝓝 p, C p a j y = radialHeatCoefficientSection g p j
            ((trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
              (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) c).symmL ℝ p a) y) := by
  obtain ⟨D, hD, hcD, hDB, hDf, T, -, -, hgerm, -, -, hsm, -, -, -, -, hR⟩ :=
    exists_radial_alternating_heat_coefficients_joint_residual g hEnorm c
      (standardDiagonalInverseBranch g hEnorm c) (trivializationAt E (TangentSpace I) c)
      (mem_baseSet_trivializationAt E (TangentSpace I) c) 2
      (trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ) (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) c)
      (mem_baseSet_trivializationAt _ _ c) (actualPotential_c1r g) (actualPotential_c1r g).contMDiff
  exact exists_abstract_joint_coefficients_c1r g hEnorm _ _
    (mem_baseSet_trivializationAt E (TangentSpace I) c) _ hD hcD hDB hDf T hgerm hsm hR

end JointPackage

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
private abbrev columnTangentContinuity_c1r :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)
variable [columnTangentContinuity_c1r (I := I) (M := M)]
attribute [local instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
private local instance branchCompleteModel : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance branchTwoFormFinite (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
private local instance branchMeasurable : MeasurableSpace M := borel M
private local instance branchBorel : BorelSpace M := ⟨rfl⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [CompactSpace M]
  [T2Space (TangentBundle I M)] [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [columnTangentContinuity_c1r (I := I) (M := M)] in
private theorem residualE_iff_c1r (g : SmoothRiemannianMetric I M) (d : ℝ) (en : M → ℝ)
    (A : ℕ → ∀ q : M, TangentSpace I q [⋀^Fin 2]→L[ℝ] ℝ) (N : ℕ) (s : ℝ) (q : M) :
    ResidualE_c1r g d en A N s q ↔
      deriv (fun r => bundleGaussianPolynomial d en A N r q) s -
          (rawBundleConnLap g ((LeviCivita g).alternating 2)
              (bundleGaussianPolynomial d en A N s) q -
            metricTwoFormCurvaturePotential g q (bundleGaussianPolynomial d en A N s q)) =
        (-((4 * Real.pi * s) ^ (-d / 2) * Real.exp (-en q / (2 * s))) * s ^ N) •
          (rawBundleConnLap g ((LeviCivita g).alternating 2) (A N) q -
            metricTwoFormCurvaturePotential g q (A N q)) := Iff.rfl

/-- **Centre-uniform `d⋆` column expansion (Riemannian instance form).** For every centre `c`
there are a neighbourhood `U` and a constant `A` such that for every `p ∈ U` and every
two-covector `b` at `p` of squared tensor norm at most two there are global forms `β j` with the
germs at `p` of the radial heat coefficients `U_j b`, `j ≤ 6`, and
`|(d⋆ K(t, ·, p) b)(p) - (4πt)^(-3/2) Σ_{j ≤ 6} t^j (d⋆ β j)(p)| ≤ A t` for `0 < t ≤ 1`. -/
theorem exists_uniform_dStar_twoFormHeatKernel_radial_column_expansion_of_isMetricNorm3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (hEnorm : IsMetricNorm g)
    (c : M) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner b b ≤ 2 →
        ∃ β : ℕ → DifferentialForm I M 2,
          (∀ j ≤ 6, ∀ᶠ y in 𝓝 p, β j y = radialHeatCoefficientSection g p j b y) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (dStar3 g o (twoFormHeatColumn3 g o t ht p b) p -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β j) p)
            (dStar3 g o (twoFormHeatColumn3 g o t ht p b) p -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β j) p)
            ≤ (A * t) ^ 2 := by
  obtain ⟨D, hD, hcD, hDB, hDf, C, hC, hR, hgerm⟩ :=
    exists_abstract_actual_joint_coefficients_c1r g hEnorm c
  have hd : (Module.finrank ℝ E : ℝ) = 3 := by
    rw [o.dimension_eq]
    norm_num
  obtain ⟨U, hU, hcU, hUc, hUD, hcolr⟩ :=
    exists_uniform_dStar_twoFormHeatKernel_diagonal_column_expansion3 g o hEnorm
      (standardDiagonalInverseBranch g hEnorm c) hD hcD hDB C hC
      (fun z hz a N s hs => (residualE_iff_c1r g _ _ _ N s z.2).mp (hR z hz a N s hs)) 6 le_rfl
  set f := trivializationAt (E [⋀^Fin 2]→L[ℝ] ℝ)
    (fun p : M => TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) c with hf
  have hUf : closure U ⊆ f.baseSet := fun p hp => hDf (p, p) (hUD p hp)
  obtain ⟨r, hr⟩ :=
    exists_norm_continuousLinearMapAt_le_of_twoFormMetricData_inner_le_two3 g f hUc hUf
  obtain ⟨A, hA, hAll⟩ := hcolr r
  refine ⟨U, hU, hcU, A, hA, fun p hp b hb => ?_⟩
  have hpc : p ∈ closure U := subset_closure hp
  have hpD : (p, p) ∈ D := hUD p hpc
  obtain ⟨a, ha⟩ : ∃ a : E [⋀^Fin 2]→L[ℝ] ℝ, a = f.continuousLinearMapAt ℝ p b := ⟨_, rfl⟩
  have har : ‖a‖ ≤ r := by
    rw [ha]
    exact hr p hpc b hb
  have hsymm : f.symmL ℝ p a = b := by
    rw [ha]
    exact f.symmL_continuousLinearMapAt (R := ℝ) (hUf hpc) b
  obtain ⟨β, hβg, hβt⟩ := hAll p hp a har
  refine ⟨β, fun j _ => ?_, fun t ht ht1 => ?_⟩
  · filter_upwards [hβg j, hgerm p hpD a j] with y h1 h2
    rw [h1, h2, hsymm]
  · have h := hβt t ht ht1
    have hC0 : C p a 0 p = b := by
      rw [(hgerm p hpD a 0).self_of_nhds, hsymm, radialHeatCoefficientSection_zero,
        radialHeatLeadingSection_center]
    rw [hC0, hd] at h
    exact h

end Branch

section Adapter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- Instance adapter (as in `IndexTheory.Analysis.RadialHeatColumnExpansion`, where it is
private): a statement about a smooth Riemannian metric on a compact manifold may be proved
with the Riemannian bundle structure, the Riemannian distance and its completeness available
as instances. -/
private theorem columnExpansion_of_riemannianBundle_instances_c1r
    (g : SmoothRiemannianMetric I M) {motive : Prop}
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

section Plain
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Centre-uniform `d⋆` column expansion of the two-form heat kernel.** On a compact
oriented Riemannian three-manifold, every centre `c` has a neighbourhood `U` and a constant `A`
such that for every `p ∈ U` and every two-covector `b` at `p` with `⟨b, b⟩ ≤ 2` there are global
two-forms `β j` with the germs at `p` of the radial heat coefficients `U_j b` (`j ≤ 6`) and
`|(d⋆ K(t, ·, p) b)(p) - (4πt)^(-3/2) Σ_{j ≤ 6} t^j (d⋆ β j)(p)| ≤ A t` for `0 < t ≤ 1`. -/
theorem exists_uniform_dStar_twoFormHeatKernel_radial_column_expansion3
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3) (c : M) :
    ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ p ∈ U, ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
        (twoFormMetricData g p).inner b b ≤ 2 →
        ∃ β : ℕ → DifferentialForm I M 2,
          (∀ j ≤ 6, ∀ᶠ y in 𝓝 p, β j y = radialHeatCoefficientSection g p j b y) ∧
        ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
          (twoFormMetricData g p).inner
            (dStar3 g o (twoFormHeatColumn3 g o t ht p b) p -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β j) p)
            (dStar3 g o (twoFormHeatColumn3 g o t ht p b) p -
              ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
                ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β j) p)
            ≤ (A * t) ^ 2 := by
  have : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  exact columnExpansion_of_riemannianBundle_instances_c1r g fun hEnorm =>
    exists_uniform_dStar_twoFormHeatKernel_radial_column_expansion_of_isMetricNorm3 g o hEnorm c

end Plain

end Analysis

end DStarRadialColumn

section DStarTraceAssembly
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators InnerProductSpace

namespace Analysis

private theorem c1a_metric_abs_inner_le {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] (D : MetricFiberData V) (v w : V)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hv : D.inner v v ≤ a ^ 2)
    (hw : D.inner w w ≤ b ^ 2) : |D.inner v w| ≤ a * b := by
  let W := EuclideanSpace ℝ (Fin (Module.finrank ℝ V))
  obtain ⟨e, he⟩ := D.exists_metric_continuousLinearEquiv
    (MetricFiberData.ofInnerProductSpace (F := W)) (by simp [W])
  have hn (u : V) : D.inner u u = ‖e u‖ ^ 2 := by
    rw [← he, MetricFiberData.ofInnerProductSpace_inner, real_inner_self_eq_norm_sq]
  have hva : ‖e v‖ ≤ a := (sq_le_sq₀ (norm_nonneg _) ha).mp (by rw [← hn]; exact hv)
  have hwb : ‖e w‖ ≤ b := (sq_le_sq₀ (norm_nonneg _) hb).mp (by rw [← hn]; exact hw)
  rw [← he, MetricFiberData.ofInnerProductSpace_inner]
  exact (abs_real_inner_le_norm _ _).trans
    (mul_le_mul hva hwb (norm_nonneg _) ha)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

private local instance (x : M) :
    FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite

/-- **Fibre-trace expansion of the local `d⋆` heat trace at one centre.** If the diagonal
`d⋆`-columns at `p` admit the Gaussian expansion of order six with error `A t` for inputs of
squared fibre norm at most two (with coefficient forms having the germs of the radial heat
coefficients), and the `c₁` trace identity holds at `p`, then (using `c₀ = 0`) the local trace
`tr[(d⋆) K_t(p, p)]` differs from `(4πt)^(-3/2) Σ_{j < 5} t^(j+2) c_j` by at most
`(rank Λ²) A t` for `0 < t ≤ 1`, for suitable real numbers `c_j`. -/
theorem exists_dStarHeatTraceDensity3_expansion_of_column (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3) (p : M) {A : ℝ} (hA : 0 ≤ A)
    (hcol : ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ,
      (twoFormMetricData g p).inner b b ≤ 2 →
      ∃ β : ℕ → DifferentialForm I M 2,
        (∀ j ≤ 6, ∀ᶠ y in 𝓝 p, β j y = radialHeatCoefficientSection g p j b y) ∧
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (dStar3 g o (twoFormHeatColumn3 g o t ht p b) p -
            ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β j) p)
          (dStar3 g o (twoFormHeatColumn3 g o t ht p b) p -
            ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β j) p)
          ≤ (A * t) ^ 2)
    (hc₁ : ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (dStar3 g o (β i) p) = 0) :
    ∃ c : ℕ → ℝ, ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      |dStarHeatTraceDensity3 g o t ht p -
        (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range 5, t ^ (j + 2) * c j| ≤
        (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ) : ℝ) * A * t := by
  classical
  let F := TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ
  let D := twoFormMetricData g p
  let : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := D.toNormedAddCommGroupOfTopology.toSeminormedAddCommGroup
  let : InnerProductSpace ℝ F := D.toInnerProductSpaceOfTopology
  let e := stdOrthonormalBasis ℝ F
  have he1 : ∀ i, D.inner (e i) (e i) = 1 := by
    intro i
    change ⟪e i, e i⟫_ℝ = 1
    rw [real_inner_self_eq_norm_sq, e.orthonormal.1 i, one_pow]
  have hcol' : ∀ i, ∃ β : ℕ → DifferentialForm I M 2,
      (∀ j ≤ 6, ∀ᶠ y in 𝓝 p, β j y = radialHeatCoefficientSection g p j (e i) y) ∧
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        D.inner (dStar3 g o (twoFormHeatColumn3 g o t ht p (e i)) p -
            ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β j) p)
          (dStar3 g o (twoFormHeatColumn3 g o t ht p (e i)) p -
            ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β j) p) ≤ (A * t) ^ 2 :=
    fun i => hcol (e i) (by rw [he1]; norm_num)
  choose β hβg hβt using hcol'
  let cc : ℕ → ℝ := fun j => ∑ i, D.inner (e i) (dStar3 g o (β i j) p)
  refine ⟨fun j => cc (j + 2), fun t ht ht1 => ?_⟩
  have htr : dStarHeatTraceDensity3 g o t ht p =
      ∑ i, D.inner (e i) (dStar3 g o (twoFormHeatColumn3 g o t ht p (e i)) p) := by
    unfold dStarHeatTraceDensity3
    rw [LinearMap.trace_eq_sum_inner _ e]
    rfl
  have hc0 : cc 0 = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [IndexTheory.dStar3_eq_zero_of_germ_radialHeatCoefficient_zero3 g o p (e i) (β i 0)
      (hβg i 0 (by norm_num))]
    simp only [MetricFiberData.inner, map_zero]
  have hc1 : cc 1 = 0 := by
    have h := hc₁ e.toBasis (fun i => β i 1) (fun i => by
      simpa only [OrthonormalBasis.coe_toBasis] using hβg i 1 (by norm_num))
    rw [← h]
    apply Finset.sum_congr rfl
    intro i _
    rw [Module.Basis.coord_apply, OrthonormalBasis.coe_toBasis_repr_apply,
      OrthonormalBasis.repr_apply_apply]
    rfl
  have hG : ∀ i, D.inner (e i) (((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
        ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β i j) p) =
      (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) *
        ∑ j ∈ Finset.range (6 + 1), t ^ j * D.inner (e i) (dStar3 g o (β i j) p) := by
    intro i
    simp only [MetricFiberData.inner, map_smul, map_sum, smul_eq_mul]
  have hsplit : ∑ j ∈ Finset.range (6 + 1), t ^ j * cc j =
      ∑ j ∈ Finset.range 5, t ^ (j + 2) * cc (j + 2) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ', hc0, hc1]
    simp only [mul_zero, add_zero]
  have hsumG : ∑ i, D.inner (e i) (((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
        ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β i j) p) =
      (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range 5, t ^ (j + 2) * cc (j + 2) := by
    simp only [hG]
    rw [← Finset.mul_sum, ← hsplit]
    congr 1
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
  have hdiff : dStarHeatTraceDensity3 g o t ht p -
      (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range 5, t ^ (j + 2) * cc (j + 2) =
      ∑ i, D.inner (e i) (dStar3 g o (twoFormHeatColumn3 g o t ht p (e i)) p -
        ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
          ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β i j) p) := by
    rw [htr, ← hsumG, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [MetricFiberData.inner, map_sub]
  rw [hdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i : Fin (Module.finrank ℝ F), A * t := by
      apply Finset.sum_le_sum
      intro i _
      have h := c1a_metric_abs_inner_le D (e i) _ zero_le_one (mul_nonneg hA ht.le)
        (by rw [he1, one_pow]) (hβt i t ht ht1)
      simpa only [one_mul] using h
    _ = _ := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

/-- Coefficient control of quartic polynomials by five values on `(0, 1]`. -/
private theorem c1a_coeff_bound : ∃ K : ℝ, 0 ≤ K ∧ ∀ c : ℕ → ℝ, ∀ j < 5,
    |c j| ≤ K * ∑ k : Fin 5, |∑ i ∈ Finset.range 5, (((k : ℕ) + 1 : ℝ) / 5) ^ i * c i| := by
  classical
  let τ : Fin 5 → ℝ := fun k => ((k : ℕ) + 1 : ℝ) / 5
  have hτ : Function.Injective τ := by
    intro a b h
    have h' : ((a : ℕ) : ℝ) = (b : ℕ) := by
      have := h
      simp only [τ] at this
      linarith
    exact Fin.ext (by exact_mod_cast h')
  let V := Matrix.vandermonde τ
  have hdet : IsUnit V.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr hτ)
  refine ⟨∑ j : Fin 5, ∑ k : Fin 5, |V⁻¹ j k|, by positivity, fun c j hj => ?_⟩
  let x : Fin 5 → ℝ := fun i => c i
  have hx : x = V⁻¹.mulVec (V.mulVec x) := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul V hdet, Matrix.one_mulVec]
  have hVx : ∀ k, V.mulVec x k = ∑ i ∈ Finset.range 5, τ k ^ i * c i := by
    intro k
    simp only [V, x, Matrix.mulVec, dotProduct, Matrix.vandermonde_apply]
    exact Fin.sum_univ_eq_sum_range (fun i => τ k ^ i * c i) 5
  have hcj : c j = x ⟨j, hj⟩ := rfl
  rw [hcj, hx]
  simp only [Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ k : Fin 5, (∑ j : Fin 5, ∑ k : Fin 5, |V⁻¹ j k|) * |V.mulVec x k| := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      calc |V⁻¹ ⟨j, hj⟩ k| ≤ ∑ k' : Fin 5, |V⁻¹ ⟨j, hj⟩ k'| :=
            Finset.single_le_sum (f := fun k' => |V⁻¹ ⟨j, hj⟩ k'|) (fun _ _ => abs_nonneg _)
              (Finset.mem_univ k)
        _ ≤ _ := Finset.single_le_sum (f := fun j' => ∑ k' : Fin 5, |V⁻¹ j' k'|)
              (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ _)
    _ = _ := by
      rw [← Finset.mul_sum]
      congr 1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [T2Space M] in
private theorem c1a_rpow_identity {t : ℝ} (ht : 0 < t) (j : ℕ) :
    (4 * Real.pi * t) ^ (-(3 : ℝ) / 2) * t ^ (j + 2) =
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (t ^ ((1 : ℝ) / 2) * t ^ j) := by
  rw [Real.mul_rpow (by positivity) ht.le, pow_add, ← Real.rpow_natCast t 2]
  have h : t ^ (-(3 : ℝ) / 2) * t ^ ((2 : ℕ) : ℝ) = t ^ ((1 : ℝ) / 2) := by
    rw [← Real.rpow_add ht]
    norm_num
  calc (4 * Real.pi) ^ (-(3 : ℝ) / 2) * t ^ (-(3 : ℝ) / 2) * (t ^ j * t ^ ((2 : ℕ) : ℝ))
      = (4 * Real.pi) ^ (-(3 : ℝ) / 2) * ((t ^ (-(3 : ℝ) / 2) * t ^ ((2 : ℕ) : ℝ)) * t ^ j) := by
        ring
    _ = _ := by rw [h]

/-- **Uniform `O(t^{1/2})` bound for the local `d⋆` heat trace.** If every centre has a
neighbourhood on which the diagonal `d⋆`-columns admit the order-six Gaussian expansion with a
uniform error constant, and the `c₁` trace identity holds at every point, then
`|tr[(d⋆) K_t(p, p)]| ≤ K t^{1/2}` for all `p` and `0 < t ≤ 1`. -/
theorem exists_uniform_dStarHeatTraceDensity3_bound_of_column (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 3)
    (hloc : ∀ c : M, ∃ U : Set M, IsOpen U ∧ c ∈ U ∧ ∃ A : ℝ, 0 ≤ A ∧ ∀ p ∈ U,
      ∀ b : TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ, (twoFormMetricData g p).inner b b ≤ 2 →
      ∃ β : ℕ → DifferentialForm I M 2,
        (∀ j ≤ 6, ∀ᶠ y in 𝓝 p, β j y = radialHeatCoefficientSection g p j b y) ∧
      ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
        (twoFormMetricData g p).inner
          (dStar3 g o (twoFormHeatColumn3 g o t ht p b) p -
            ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β j) p)
          (dStar3 g o (twoFormHeatColumn3 g o t ht p b) p -
            ((4 * Real.pi * t) ^ (-(3 : ℝ) / 2)) •
              ∑ j ∈ Finset.range (6 + 1), t ^ j • dStar3 g o (β j) p)
          ≤ (A * t) ^ 2)
    (hc₁ : ∀ p : M,
      ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (dStar3 g o (β i) p) = 0) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 → ∀ p : M,
      |dStarHeatTraceDensity3 g o t ht p| ≤ K * t ^ ((1 : ℝ) / 2) := by
  classical
  choose U hU hcU A hA hcol using hloc
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun c _ => Set.mem_iUnion.mpr ⟨c, hcU c⟩)
  let Ab : ℝ := ∑ c ∈ s, A c
  have hAb : 0 ≤ Ab := Finset.sum_nonneg fun c _ => hA c
  let R : ℝ := (Module.finrank ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) : ℝ)
  have hR : 0 ≤ R := Nat.cast_nonneg _
  -- node bounds
  let node : Fin 5 → ℝ := fun k => ((k : ℕ) + 1 : ℝ) / 5
  have hnode0 : ∀ k, 0 < node k := fun k => by positivity
  have hnode1 : ∀ k, node k ≤ 1 := fun k => by
    have := k.isLt
    simp only [node]
    rw [div_le_one (by norm_num)]
    have h : ((k : ℕ) : ℝ) ≤ 4 := by exact_mod_cast Nat.lt_succ_iff.mp this
    linarith
  have hS : ∀ k : Fin 5, ∃ S : ℝ, ∀ x : M,
      |dStarHeatTraceDensity3 g o (node k) (hnode0 k) x| ≤ S := by
    intro k
    obtain ⟨S, hS⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_dStarHeatTraceDensity3 g o (hnode0 k)).continuousOn
    exact ⟨S, fun x => by simpa only [Real.norm_eq_abs] using hS x (Set.mem_univ x)⟩
  choose S hSb using hS
  let w : Fin 5 → ℝ := fun k => (4 * Real.pi) ^ (-(3 : ℝ) / 2) * node k ^ ((1 : ℝ) / 2)
  have hw : ∀ k, 0 < w k := fun k => by
    have := hnode0 k
    positivity
  obtain ⟨KV, hKV, hcoef⟩ := c1a_coeff_bound
  let Cb : ℝ := KV * ∑ k : Fin 5, (|S k| + R * Ab * node k) / w k
  have hCb : 0 ≤ Cb := mul_nonneg hKV (Finset.sum_nonneg fun k _ => div_nonneg
    (add_nonneg (abs_nonneg _) (mul_nonneg (mul_nonneg hR hAb) (hnode0 k).le)) (hw k).le)
  refine ⟨(4 * Real.pi) ^ (-(3 : ℝ) / 2) * (5 * Cb) + R * Ab, by positivity,
    fun t ht ht1 p => ?_⟩
  -- the centre's neighbourhood
  obtain ⟨c, hcs, hpc⟩ : ∃ c ∈ s, p ∈ U c := by
    have hp := hs (Set.mem_univ p)
    simp only [Set.mem_iUnion] at hp
    obtain ⟨c, hc, hpc⟩ := hp
    exact ⟨c, hc, hpc⟩
  have hAc : A c ≤ Ab := Finset.single_le_sum (f := A) (fun c _ => hA c) hcs
  obtain ⟨cf, hcf⟩ := exists_dStarHeatTraceDensity3_expansion_of_column g o p (hA c)
    (hcol c p hpc) (hc₁ p)
  have hexp : ∀ (τ : ℝ) (hτ : 0 < τ), τ ≤ 1 →
      |dStarHeatTraceDensity3 g o τ hτ p - (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
        (τ ^ ((1 : ℝ) / 2) * ∑ j ∈ Finset.range 5, τ ^ j * cf j)| ≤ R * Ab * τ := by
    intro τ hτ hτ1
    have h := hcf τ hτ hτ1
    have hid : (4 * Real.pi * τ) ^ (-(3 : ℝ) / 2) * ∑ j ∈ Finset.range 5, τ ^ (j + 2) * cf j =
        (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
          (τ ^ ((1 : ℝ) / 2) * ∑ j ∈ Finset.range 5, τ ^ j * cf j) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← mul_assoc, c1a_rpow_identity hτ j]
      ring
    rw [hid] at h
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAc hR) hτ.le
  -- coefficient bound
  have hQ : ∀ k : Fin 5, |∑ i ∈ Finset.range 5, node k ^ i * cf i| ≤
      (|S k| + R * Ab * node k) / w k := by
    intro k
    rw [le_div_iff₀ (hw k)]
    have h := hexp (node k) (hnode0 k) (hnode1 k)
    have hb := hSb k p
    have habs : |w k * ∑ i ∈ Finset.range 5, node k ^ i * cf i| ≤ |S k| + R * Ab * node k := by
      have e : w k * ∑ i ∈ Finset.range 5, node k ^ i * cf i =
          (4 * Real.pi) ^ (-(3 : ℝ) / 2) *
            (node k ^ ((1 : ℝ) / 2) * ∑ j ∈ Finset.range 5, node k ^ j * cf j) := by
        simp only [w]
        ring
      rw [e]
      have h1 := abs_sub_abs_le_abs_sub (dStarHeatTraceDensity3 g o (node k) (hnode0 k) p)
        ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
          (node k ^ ((1 : ℝ) / 2) * ∑ j ∈ Finset.range 5, node k ^ j * cf j))
      have h2 := abs_sub_comm (dStarHeatTraceDensity3 g o (node k) (hnode0 k) p)
        ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
          (node k ^ ((1 : ℝ) / 2) * ∑ j ∈ Finset.range 5, node k ^ j * cf j))
      have h3 := abs_sub_abs_le_abs_sub
        ((4 * Real.pi) ^ (-(3 : ℝ) / 2) *
          (node k ^ ((1 : ℝ) / 2) * ∑ j ∈ Finset.range 5, node k ^ j * cf j))
        (dStarHeatTraceDensity3 g o (node k) (hnode0 k) p)
      have h4 := le_abs_self (S k)
      linarith
    rw [abs_mul, abs_of_pos (hw k)] at habs
    linarith
  have hc5 : ∀ j < 5, |cf j| ≤ Cb := by
    intro j hj
    refine (hcoef cf j hj).trans (mul_le_mul_of_nonneg_left ?_ hKV)
    exact Finset.sum_le_sum fun k _ => hQ k
  -- final estimate
  have hQt : |∑ j ∈ Finset.range 5, t ^ j * cf j| ≤ 5 * Cb := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ Finset.range 5, Cb := by
        apply Finset.sum_le_sum
        intro j hj
        rw [abs_mul, abs_of_nonneg (pow_nonneg ht.le j)]
        calc t ^ j * |cf j| ≤ 1 * |cf j| :=
              mul_le_mul_of_nonneg_right (pow_le_one₀ ht.le ht1) (abs_nonneg _)
          _ ≤ Cb := by rw [one_mul]; exact hc5 j (Finset.mem_range.mp hj)
      _ = 5 * Cb := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  have hsq : t ≤ t ^ ((1 : ℝ) / 2) := by
    have h := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num : (1 : ℝ) / 2 ≤ 1)
    rwa [Real.rpow_one] at h
  have hroot : 0 ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_nonneg ht.le _
  have hmain := hexp t ht ht1
  have hP : |(4 * Real.pi) ^ (-(3 : ℝ) / 2) *
      (t ^ ((1 : ℝ) / 2) * ∑ j ∈ Finset.range 5, t ^ j * cf j)| ≤
      (4 * Real.pi) ^ (-(3 : ℝ) / 2) * (5 * Cb) * t ^ ((1 : ℝ) / 2) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (4 * Real.pi) ^ (-(3 : ℝ) / 2)),
      abs_of_nonneg hroot]
    have := mul_le_mul_of_nonneg_left hQt hroot
    have hpos : (0 : ℝ) < (4 * Real.pi) ^ (-(3 : ℝ) / 2) := by positivity
    nlinarith
  have htri := abs_sub_abs_le_abs_sub (dStarHeatTraceDensity3 g o t ht p)
    ((4 * Real.pi) ^ (-(3 : ℝ) / 2) * (t ^ ((1 : ℝ) / 2) * ∑ j ∈ Finset.range 5, t ^ j * cf j))
  have hRt : R * Ab * t ≤ R * Ab * t ^ ((1 : ℝ) / 2) :=
    mul_le_mul_of_nonneg_left hsq (mul_nonneg hR hAb)
  nlinarith

end Analysis

end DStarTraceAssembly

section DStarSmallTime
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open IndexTheory.SpectralEta IndexTheory.Analysis
open scoped Manifold ContDiff Topology BigOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- **Small-time bound for the signed heat trace of the odd signature operator, assuming the
`c₁` identity.** On a closed oriented Riemannian three-manifold, if at every point `p` the
fibre trace of `a ↦ (d⋆ β_a)(p)` vanishes for global forms `β_a` with the germs at `p` of the
first radial heat coefficients `U₁ a` (the `c₁ = 0` identity), then for the spectrum `lam` of the
even signature operator `B` (with its smooth eigenbasis), `Σ sign(λ) e^{-tλ²} = O(t^{1/2})` as
`t → 0⁺`; in particular `= O(t^{-b})` for every `b ≥ -1/2`. The leading coefficient `c₀ = 0` is
proved (`dStar3_eq_zero_of_germ_radialHeatCoefficient_zero3`); the `d⋆` column remainder and
the centre-uniform expansion are proved; the coefficients of order `≥ 2` are controlled by a
Vandermonde argument. -/
theorem exists_evenSignatureOperator3_eigenbasis_signedHeatTrace_isBigO_of_c1
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 3)
    (hc₁ : ∀ p : M,
      ∀ (b : Module.Basis (Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))) ℝ
        (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ))
      (β : Fin (Module.finrank ℝ (TangentSpace I p [⋀^Fin 2]→L[ℝ] ℝ)) → DifferentialForm I M 2),
      (∀ i, ∀ᶠ y in 𝓝 p, β i y = radialHeatCoefficientSection g p 1 (b i) y) →
      ∑ i, b.coord i (dStar3 g o (β i) p) = 0) :
    ∃ (ι : Type) (b : HilbertBasis ι ℝ (evenFormL2 g))
      (φ : ι → DifferentialForm I M 0 × DifferentialForm I M 2) (lam : ι → ℝ),
      (∀ i, evenFormToL2 g (φ i) = b i) ∧
      (∀ i, evenSignatureOperator3 g o (φ i) = lam i • φ i) ∧
      (∀ L : ℝ, {i | |lam i| ≤ L}.Finite) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ i, lam i = 0 ∨ c ≤ |lam i|) ∧
      (∃ σ : ℝ, 0 < σ ∧ Summable fun i => |lam i| ^ (-σ)) ∧
      signedHeatTrace lam =O[𝓝[>] 0] (fun t : ℝ => t ^ ((1 : ℝ) / 2)) := by
  obtain ⟨K, hK, hbd⟩ := exists_uniform_dStarHeatTraceDensity3_bound_of_column g o
    (fun c => exists_uniform_dStar_twoFormHeatKernel_radial_column_expansion3 g o c) hc₁
  obtain ⟨ι, b, φ, lam, h1, h2, h3, h4, h5, h6⟩ :=
    exists_evenSignatureOperator3_eigenbasis_signedHeatTrace_eq_integral g o
  refine ⟨ι, b, φ, lam, h1, h2, h3, h4, h5, ?_⟩
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  apply Asymptotics.IsBigO.of_bound
    (K * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ)
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  rw [h6 t ht.1, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg ht.1.le _)]
  have h := norm_integral_le_of_norm_le_const
    (μ := riemannianVolumeMeasure (I := I) (M := M) g)
    (f := dStarHeatTraceDensity3 g o t ht.1) (C := K * t ^ ((1 : ℝ) / 2))
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs]
      exact hbd t ht.1 ht.2.le x)
  calc _ ≤ K * t ^ ((1 : ℝ) / 2) * (riemannianVolumeMeasure (I := I) (M := M) g).real Set.univ :=
        h
    _ = _ := by ring

end DStarSmallTime

end IndexTheory
