import IndexTheory.Analysis.SmoothOneFormHeatSemigroup
import IndexTheory.Analysis.OneFormWeylCounting
import IndexTheory.Analysis.HeatSummabilityOfCounting
import IndexTheory.Analysis.HeatWeightMoments
import IndexTheory.Geometry.HodgeLaplacianOneForm4

/-!
# Summable heat weights for the one-form Hodge spectrum

A polynomial bound for the number of eigenmodes of `Δ₁` below a cutoff, and summability of
the heat weights `e^{-tν}` and their moments over the one-form eigenbasis.
-/

noncomputable section
open Bundle Manifold DifferentialGeometry
open scoped Manifold ContDiff

namespace IndexTheory
open Analysis

section PortOneFormHeatSummability
open Bundle Manifold DifferentialGeometry Module.End
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open scoped Manifold ContDiff


private theorem shifted_polynomial_bound_K1TwoFormHeatSummability {K C L : ℝ}
    (hK : 0 ≤ K) (hC : 0 ≤ C) (hL : 0 ≤ L) :
    K * (L + C + 2) ^ 12 ≤ (K * (C + 2) ^ 12) * (L + 1) ^ 12 := by
  have hcmp : L + C + 2 ≤ (C + 2) * (L + 1) := by
    nlinarith [mul_nonneg hL hC]
  calc
    _ ≤ K * ((C + 2) * (L + 1)) ^ 12 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hcmp 12) hK
    _ = _ := by rw [mul_pow]; ring

private theorem finite_sublevels_of_nonneg_K1TwoFormHeatSummability {ι : Type*} (rate : ι → ℝ)
    (hn : ∀ i, 0 ≤ rate i) (hf : ∀ L : ℝ, 0 ≤ L → {i | rate i ≤ L}.Finite) :
    ∀ L : ℝ, {i | rate i ≤ L}.Finite := by
  intro L
  by_cases hL : 0 ≤ L
  · exact hf L hL
  · have he : {i | rate i ≤ L} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact (lt_of_not_ge hL).trans_le (hn i)
    rw [he]
    exact Set.finite_empty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [T2Space M]

/-- A polynomial bound for actual Hodge eigenmodes, with multiplicity.
The exponent is sufficient for heat summability and is not asserted sharp. -/
theorem exists_oneFormEigenmodes_polynomial_count
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    ∃ K : ℝ, 0 < K ∧ ∀ L : ℝ, 0 ≤ L →
      (Nat.card {i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ)) |
        (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1) ≤ L} : ℝ) ≤
      K * (L + 1) ^ 12 := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨K, hK, hcount⟩ := tensorEigen_counting_leK1 g
  let : NormedAddCommGroup (DifferentialGeometry.Integral.L2.TensorL2 0 1 g) := inferInstance
  let : NormedSpace ℝ (DifferentialGeometry.Integral.L2.TensorL2 0 1 g) := inferInstance
  have hexp : weylSobolevExp (E := E) = 12 := by
    rw [weylSobolevExp, o.dimension_eq]
  refine ⟨K * (‖tensorL2OneFormCurvaturePotential g‖ + 2) ^ 12,
    by positivity, fun L hL => ?_⟩
  have hrough := hcount (L + ‖tensorL2OneFormCurvaturePotential g‖ + 2)
  rw [hexp, Real.rpow_natCast] at hrough
  calc
    _ ≤ (Nat.card {i : DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx g 0 1 |
        1 + DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation.TensorEigenIdx.lambda i < L + ‖tensorL2OneFormCurvaturePotential g‖ + 2} : ℝ) := by
      exact_mod_cast oneFormEigenmodes_count_le_roughModeCount g o hL
    _ ≤ K * (L + ‖tensorL2OneFormCurvaturePotential g‖ + 2) ^ 12 := hrough
    _ ≤ _ := shifted_polynomial_bound_K1TwoFormHeatSummability hK.le (norm_nonneg _) hL

/-- The heat weights of the actual one-form Hodge spectrum are summable for
all positive times, including all multiplicities. -/
theorem summable_oneFormHeat_weights
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t) :
    Summable (fun i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
      Real.exp (-t * ((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)))) := by
  let J := Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ))
  let rate : J → ℝ := fun i =>
    (i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)
  have hn : ∀ i : J, 0 ≤ rate i := fun i =>
    oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg g o i.1.property
  have hf : ∀ L : ℝ, {i : J | rate i ≤ L}.Finite :=
    finite_sublevels_of_nonneg_K1TwoFormHeatSummability rate hn (fun L hL => oneFormEigenmodes_le_finite g o hL)
  obtain ⟨K, _, hcount⟩ := exists_oneFormEigenmodes_polynomial_count g o
  exact Real.summable_exp_neg_mul_of_polynomial_count rate hn hf K 12 hcount ht


/-- Every nonnegative integer moment of the actual Hodge spectrum has a
summable heat weight at positive time. -/
theorem summable_oneFormHeat_moments
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    {t : ℝ} (ht : 0 < t) (m : ℕ) :
    Summable (fun i : Σ μ : Eigenvalues (oneFormCurvatureShiftedResolvent g).toLinearMap,
        Fin (Module.finrank ℝ (eigenspace (oneFormCurvatureShiftedResolvent g).toLinearMap μ)) =>
      ((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)) ^ m *
        Real.exp (-t * ((i.1 : ℝ)⁻¹ - (‖alternatingL2OneFormCurvaturePotential g‖ + 1)))) := by
  exact Real.summable_pow_mul_exp_neg_mul_of_halfTime _
    (fun i => oneFormCurvatureShiftedResolvent_inv_eigenvalue_sub_shift_nonneg
      g o i.1.property) ht (summable_oneFormHeat_weights g o (by positivity)) m

end PortOneFormHeatSummability

end IndexTheory
