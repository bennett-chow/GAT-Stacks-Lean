import IndexTheory.Connection.ConnectionPotentialLaplacianParameter
import IndexTheory.Geometry.MetricFormPairingParameter
import IndexTheory.Geometry.TwoFormCurvaturePotential
import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating

/-! # Compact-family bounds for powers of the two-form heat operator -/
noncomputable section
open Bundle CovariantDerivative Set DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- On a compact family, every prescribed finite collection of powers of the
actual two-form heat generator has a common exterior-metric bound. Parameters
are retained in the compact set, so this includes varying centers and input forms. -/
theorem exists_compact_bound_iterate_twoFormHeatOperator
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)} (hU : IsOpen U)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {K : Set (P × M)} (hK : IsCompact K) (hKU : K ⊆ U) (r : ℕ) :
    let L := fun τ x => rawBundleConnLap g ((LeviCivita g).alternating 2) τ x -
      metricTwoFormCurvaturePotential g x (τ x)
    ∃ C ≥ 0, ∀ z ∈ K, ∀ j ≤ r,
      metricExteriorInnerAt g z.2 ((L^[j]) (σ z.1) z.2)
        ((L^[j]) (σ z.1) z.2) ≤ C := by
  classical
  let L := fun τ x => rawBundleConnLap g ((LeviCivita g).alternating 2) τ x -
    metricTwoFormCurvaturePotential g x (τ x)
  let A := fun j p => (L^[j]) (σ p)
  have hA (j : ℕ) : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, A j z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U :=
    contMDiffOn_iterate_rawBundleConnLap_sub_partial g ((LeviCivita g).alternating 2)
      inferInstance (metricTwoFormCurvaturePotential g)
      (metricTwoFormCurvaturePotential g).contMDiff hU hσ j
  let f := fun j (z : P × M) => metricExteriorInnerAt g z.2 (A j z.1 z.2) (A j z.1 z.2)
  have hf (j : ℕ) : ContinuousOn (f j) K :=
    (contMDiffOn_metricExteriorInnerAt_partial g (hA j) (hA j)).continuousOn.mono hKU
  choose C hC using fun j : Fin (r + 1) => hK.exists_bound_of_continuousOn (hf j)
  refine ⟨∑ j, max (C j) 0, Finset.sum_nonneg (fun j _ => le_max_right _ _), ?_⟩
  intro z hz j hj
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hb : f j z ≤ C i := (le_abs_self _).trans (by
    simpa only [Real.norm_eq_abs] using hC i z hz)
  exact hb.trans ((le_max_left _ _).trans (Finset.single_le_sum
    (fun k _ => le_max_right (C k) 0) (Finset.mem_univ i)))

end IndexTheory
