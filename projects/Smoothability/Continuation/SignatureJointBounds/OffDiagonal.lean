import Continuation.SignatureJointBounds.GaussianBound
import Continuation.DiracGaussianDecay.ScalarDecay

/-! Gaussian bounds in the unchanged two-form tensor metric. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- Away from the zero phase, the compact-family original two-form Gaussian source is
bounded by every real time power, uniformly throughout each bounded positive time interval. -/
theorem exists_compact_bound_twoForm_gaussian_source_offDiagonal (g : SmoothRiemannianMetric I M)
    {U : Set (P × M)} (hU : IsOpen U)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (φ : P → M → ℝ) (hφ : ContinuousOn (Function.uncurry φ) C)
    (hpos : ∀ z ∈ C, 0 < φ z.1 z.2) (N : ℕ) (b T : ℝ) :
    ∃ A ≥ 0, ∀ z ∈ C, ∀ t ∈ Ioc 0 T,
      let v := (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-φ z.1 z.2 / (2 * t))) * t ^ N) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2) (σ z.1) z.2 -
          metricTwoFormCurvaturePotential g z.2 (σ z.1 z.2))
      (twoFormMetricData g z.2).inner v v ≤
        A * t ^ b := by
  obtain ⟨B, hB, hbound⟩ := exists_compact_bound_twoForm_gaussian_source g hU hσ hC hCU φ N
  obtain ⟨c, hc, hcφ⟩ := hC.exists_forall_le' hφ (a := 0) hpos
  obtain ⟨D, hD, hdecay⟩ := Real.exists_rpow_mul_exp_neg_div_le_rpow
    (2 * N - (Module.finrank ℝ E : ℝ)) b T hc
  refine ⟨B * D, mul_nonneg hB hD.le, fun z hz t ht => ?_⟩
  have h := mul_le_mul_of_nonneg_left (hdecay t ht (φ z.1 z.2) (hcφ z hz)) hB
  exact (hbound z hz t ht.1).trans (by simpa only [mul_assoc] using h)

end IndexTheory
