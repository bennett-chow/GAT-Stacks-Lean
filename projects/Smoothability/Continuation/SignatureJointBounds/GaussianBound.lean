import Continuation.SignatureJointBounds.SourceBound
import Continuation.DiracGaussianDecay.ScalarDecay

/-! Gaussian bounds in the unchanged two-form tensor metric. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff
namespace IndexTheory

private theorem gaussian_factor_sq (d φ : ℝ) (N : ℕ) {t : ℝ} (ht : 0 < t) :
    (-((4 * Real.pi * t) ^ (-d / 2) * Real.exp (-φ / (2 * t))) * t ^ N) ^ 2 =
      (4 * Real.pi) ^ (-d) * t ^ (2 * N - d) * Real.exp (-φ / t) := by
  have hbase : ((4 * Real.pi * t) ^ (-d / 2)) ^ 2 =
      (4 * Real.pi) ^ (-d) * t ^ (-d) := by
    rw [← Real.rpow_mul_natCast (by positivity),
      show -d / 2 * (2 : ℕ) = -d by ring,
      Real.mul_rpow (by positivity) ht.le]
  have hexp : Real.exp (-φ / (2 * t)) ^ 2 = Real.exp (-φ / t) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    field_simp
  have htime : t ^ (-d) * (t ^ N) ^ 2 = t ^ (2 * N - d) := by
    rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_add ht]
    congr 1
    push_cast
    ring
  rw [mul_pow, neg_sq, mul_pow, hbase, hexp]
  calc
    _ = (4 * Real.pi) ^ (-d) * (t ^ (-d) * (t ^ N) ^ 2) * Real.exp (-φ / t) := by ring
    _ = _ := by rw [htime]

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

/-- The Gaussian multiple of the original two-form heat source has one compact-family bound
with its exact dimension, time power and exponential decay. No phase positivity is needed. -/
theorem exists_compact_bound_twoForm_gaussian_source (g : SmoothRiemannianMetric I M)
    {U : Set (P × M)} (hU : IsOpen U)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (φ : P → M → ℝ) (N : ℕ) :
    ∃ A ≥ 0, ∀ z ∈ C, ∀ t > 0,
      let v := (-((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
          Real.exp (-φ z.1 z.2 / (2 * t))) * t ^ N) •
        (rawBundleConnLap g ((LeviCivita g).alternating 2) (σ z.1) z.2 -
          metricTwoFormCurvaturePotential g z.2 (σ z.1 z.2))
      (twoFormMetricData g z.2).inner v v ≤
        A * t ^ (2 * N - (Module.finrank ℝ E : ℝ)) * Real.exp (-φ z.1 z.2 / t) := by
  obtain ⟨B, hB, hbound⟩ := exists_compact_bound_twoForm_heat_source g hU hσ hC hCU
  refine ⟨(4 * Real.pi) ^ (-(Module.finrank ℝ E : ℝ)) * B, mul_nonneg
    (Real.rpow_nonneg (by positivity) _) hB, fun z hz t ht => ?_⟩
  let u := rawBundleConnLap g ((LeviCivita g).alternating 2) (σ z.1) z.2 -
    metricTwoFormCurvaturePotential g z.2 (σ z.1 z.2)
  let c := -((4 * Real.pi * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
    Real.exp (-φ z.1 z.2 / (2 * t))) * t ^ N
  have heq : (twoFormMetricData g z.2).inner (c • u) (c • u) =
      c ^ 2 * (twoFormMetricData g z.2).inner u u := by
    simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  change (twoFormMetricData g z.2).inner (c • u) (c • u) ≤ _
  rw [heq]
  have h := mul_le_mul_of_nonneg_left (hbound z hz) (sq_nonneg c)
  dsimp only [c] at h
  rw [gaussian_factor_sq _ _ _ ht] at h
  dsimp only [c]
  rw [gaussian_factor_sq _ _ _ ht]
  convert h using 1
  ring

end IndexTheory
