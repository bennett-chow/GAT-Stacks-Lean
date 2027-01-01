import IndexTheory.Analysis.TwoFormGaussianCompactBounds
import DifferentialGeometry.Analysis.Calculus.ExponentialAsymptotics

/-! # Uniform decay of Gaussian heat-generator powers away from the diagonal -/
noncomputable section
open Bundle CovariantDerivative Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [I.Boundaryless]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] [FiniteDimensional ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP} [IP.Boundaryless]
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP ∞ P] [T2Space P]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- A positive phase gap makes every fixed finite collection of heat-generator
powers decay faster than any prescribed time power, uniformly on a compact
parameter family. Any additional real power of time is allowed on the left. -/
theorem exists_compact_bound_iterate_twoFormHeatOperator_gaussian_offDiagonal
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)} (hU : IsOpen U)
    {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    {c : ℝ} (hc : 0 < c) (hec : ∀ z ∈ C, c ≤ e z.1 z.2)
    (r : ℕ) (a b T : ℝ) :
    let L := fun s x => rawBundleConnLap g ((LeviCivita g).alternating 2) s x -
      metricTwoFormCurvaturePotential g x (s x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ∈ Ioc 0 T → ∀ j ≤ r,
      let v := ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
      τ z.1 ^ a * metricExteriorInnerAt g z.2 v v ≤ A * τ z.1 ^ b := by
  classical
  obtain ⟨A, hA, hb⟩ := exists_compact_gaussian_bound_iterate_twoFormHeatOperator
    g hU he hτ hσ hC hCU r
  choose D hD hd using fun j : Fin (r + 1) =>
    Real.exists_rpow_mul_exp_neg_div_le_rpow (a - (4 * (j : ℕ) : ℕ)) b T hc
  refine ⟨A * ∑ j, D j, mul_nonneg hA (Finset.sum_nonneg (fun j _ => (hD j).le)), ?_⟩
  intro z hz ht j hj
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  let L := fun s x => rawBundleConnLap g ((LeviCivita g).alternating 2) s x -
    metricTwoFormCurvaturePotential g x (s x)
  let v := ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
  let n := metricExteriorInnerAt g z.2 v v
  have hbz := hb z hz ht.1.ne' j hj
  change metricExteriorInnerAt g z.2 (τ z.1 ^ (2*j) • v) (τ z.1 ^ (2*j) • v) ≤ _ at hbz
  rw [metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm,
    metricExteriorInnerAt_smul_left, ← mul_assoc, ← pow_add] at hbz
  have hn : τ z.1 ^ (4*j) * n ≤ A * Real.exp (-e z.1 z.2 / τ z.1) := by
    simpa only [show 2*j+2*j=4*j by omega] using hbz
  change τ z.1 ^ a * n ≤ _
  have hp : τ z.1 ^ a * n = τ z.1 ^ (a - (4*j : ℕ)) * (τ z.1 ^ (4*j) * n) := by
    rw [← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add ht.1]
    congr 2
    ring
  rw [hp]
  calc
    τ z.1 ^ (a - (4*j : ℕ)) * (τ z.1 ^ (4*j) * n) ≤
        τ z.1 ^ (a - (4*j : ℕ)) * (A * Real.exp (-e z.1 z.2 / τ z.1)) :=
      mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg ht.1.le _)
    _ = A * (τ z.1 ^ (a - (4*j : ℕ)) * Real.exp (-e z.1 z.2 / τ z.1)) := by ring
    _ ≤ A * (D i * τ z.1 ^ b) :=
      mul_le_mul_of_nonneg_left (hd i (τ z.1) ht (e z.1 z.2) (hec z hz)) hA
    _ ≤ (A * ∑ j, D j) * τ z.1 ^ b := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun j _ => (hD j).le) (Finset.mem_univ i))
        (Real.rpow_nonneg ht.1.le _)) hA

end IndexTheory
