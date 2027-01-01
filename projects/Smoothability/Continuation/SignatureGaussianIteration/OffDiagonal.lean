import Continuation.SignatureGaussianIteration.Monomial
import Continuation.DiracGaussianDecay.ScalarDecay
import Continuation.SignatureJointBounds.MetricRegularity
import Continuation.SignatureCurvaturePotential.All

/-! Uniform Gaussian bounds for finite powers of the original two-form heat operator. -/
noncomputable section
open Bundle Set TauCeti.Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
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

/-- Each prescribed finite collection of original heat-operator powers of a Gaussian
monomial decays faster than every real time power on compact families of positive phase. -/
theorem exists_compact_bound_iterate_twoFormHeatOperator_monomial_offDiagonal
    (g : SmoothRiemannianMetric I M)
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (σ z.1 z.2)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (hpos : ∀ z ∈ C, 0 < e z.1 z.2) (N r : ℕ) (b T : ℝ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ z ∈ U, g.inner z.2 (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      (metricTwoFormCurvaturePotential g) x (ψ x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc 0 T → ∀ j ≤ r,
      let v := ((L^[j]) (fun x =>
        -((4 * Real.pi * τ z.1) ^ (-(Module.finrank ℝ E : ℝ) / 2) * τ z.1 ^ N) •
          (Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x))) z.2
      (twoFormMetricData g z.2).inner v v ≤ A * τ z.1 ^ b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik
  classical
  obtain ⟨B, hB, hbound⟩ := exists_compact_bound_iterate_twoFormHeatOperator_gaussian_monomial
    g hU he hτ hσ hC hCU r heik
  obtain ⟨c, hc, hce⟩ := hC.exists_forall_le' (he.continuousOn.mono hCU) (a := 0) hpos
  choose D hD hdecay using fun j : Fin (r + 1) => Real.exists_rpow_mul_exp_neg_div_le_rpow
    (2 * N - (Module.finrank ℝ E : ℝ) - 4 * (j : ℕ)) b T hc
  refine ⟨B * ∑ j, D j, mul_nonneg hB (Finset.sum_nonneg (fun j _ => (hD j).le)), ?_⟩
  intro z hz ht j hj
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have h := mul_le_mul_of_nonneg_left (hdecay i (τ z.1) ht (e z.1 z.2) (hce z hz)) hB
  have hs : D i ≤ ∑ j, D j :=
    Finset.single_le_sum (fun j _ => (hD j).le) (Finset.mem_univ i)
  have hs' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg ht.1.le b)) hB
  have hb := hbound N z hz ht.1 j hj
  exact hb.trans (by simpa only [mul_assoc] using h.trans hs')

end IndexTheory
