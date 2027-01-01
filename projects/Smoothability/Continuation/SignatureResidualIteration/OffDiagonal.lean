import Continuation.SignatureGaussianIteration.OffDiagonal
import Continuation.SignatureResidualIteration.Rescaling
import Continuation.SignatureJointBounds.MetricRegularity
import Continuation.SignatureCurvaturePotential.All

/-! Every-order off-diagonal decay of the full original two-form Gaussian residual. -/
noncomputable section
open Bundle Set TauCeti.Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Analysis.HeatEquation
open scoped Manifold ContDiff BigOperators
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

/-- The complete finite Gaussian residual and any prescribed finite range of original
heat-operator powers decay at every real time order on compact positive-phase families.
This applies in every finite dimension and needs no coefficient transport recurrence. -/
theorem exists_compact_bound_iterate_twoFormHeatOperator_residual_offDiagonal
    (g : SmoothRiemannianMetric I M)
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {a : ℕ → P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (a k z.1 z.2)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (hpos : ∀ z ∈ C, 0 < e z.1 z.2) (r : ℕ) (b T : ℝ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ z ∈ U, g.inner z.2 (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      (metricTwoFormCurvaturePotential g) x (ψ x)
    let Q := fun p u => bundleGaussianPolynomial (Module.finrank ℝ E) (e p)
      (fun k => a k p) N u
    let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc 0 T → ∀ j ≤ r,
      let v := ((L^[j]) (R z.1)) z.2
      (twoFormMetricData g z.2).inner v v ≤ A * τ z.1 ^ b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik
  let cov := (LeviCivita g).alternating 2
  let K := metricTwoFormCurvaturePotential g
  let L := fun ψ x => rawBundleConnLap g cov ψ x - K x (ψ x)
  let Q := fun p u => bundleGaussianPolynomial (Module.finrank ℝ E) (e p)
    (fun k => a k p) N u
  let R := fun p x => deriv (fun u => Q p u x) (τ p) - L (Q p (τ p)) x
  let σ := fun p x => bundleGaussianResidualCoefficient g cov K (Module.finrank ℝ E)
    (e p) (fun k => a k p) N (τ p) x
  have hσ := contMDiffOn_bundleGaussianResidualCoefficient_partial g cov K K.contMDiff
    hU he hτ N ha (Module.finrank ℝ E)
  obtain ⟨A, hA, hbound⟩ :=
    exists_compact_bound_iterate_twoFormHeatOperator_monomial_offDiagonal g hU he hτ
      (σ := σ) hσ hC hCU hpos 0 r (b + 4) T heik
  refine ⟨A, hA, fun z hz ht j hj => ?_⟩
  let v := ((L^[j]) (fun x =>
    -((4 * Real.pi * τ z.1) ^ (-(Module.finrank ℝ E : ℝ) / 2)) •
      (Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x))) z.2
  have hv := bundleGaussianPolynomial_residual_iterate_eq g cov K K.contMDiff hU he hτ
    N ha (Module.finrank ℝ E) heik z (hCU hz) ht.1 j
  have hsmul (a : ℝ) : (twoFormMetricData g z.2).inner (a • v) (a • v) =
      a ^ 2 * (twoFormMetricData g z.2).inner v v := by
    simp only [MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hb : (twoFormMetricData g z.2).inner v v ≤ A * τ z.1 ^ (b + 4) := by
    simpa only [pow_zero, mul_one] using hbound z hz ht j hj
  have hp : (-(τ z.1 ^ 2)⁻¹) ^ 2 = τ z.1 ^ (-4 : ℝ) := by
    rw [neg_sq, inv_pow, ← pow_mul, Real.rpow_neg ht.1.le]
    norm_num
  change (twoFormMetricData g z.2).inner (((L^[j]) (R z.1)) z.2)
    (((L^[j]) (R z.1)) z.2) ≤ _
  rw [hv, hsmul, hp]
  calc
    τ z.1 ^ (-4 : ℝ) * (twoFormMetricData g z.2).inner v v ≤
        τ z.1 ^ (-4 : ℝ) * (A * τ z.1 ^ (b + 4)) :=
      mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg ht.1.le _)
    _ = A * (τ z.1 ^ (-4 : ℝ) * τ z.1 ^ (b + 4)) := by ring
    _ = A * τ z.1 ^ b := by rw [← Real.rpow_add ht.1]; congr 2; ring

end IndexTheory
