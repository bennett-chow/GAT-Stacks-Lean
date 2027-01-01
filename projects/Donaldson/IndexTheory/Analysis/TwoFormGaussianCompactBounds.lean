import IndexTheory.Connection.GaussianConnectionIteration
import IndexTheory.Geometry.MetricFormPairingParameter
import IndexTheory.Geometry.TwoFormCurvaturePotential
import DifferentialGeometry.Geometry.Connection.TensorNabla.Alternating

/-! # Uniform Gaussian bounds on compact parameter families -/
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

/-- A compact family controls the rescaled generator powers with their Gaussian
factor retained. This estimate is uniform as nonzero time approaches zero. -/
theorem exists_compact_gaussian_bound_iterate_twoFormHeatOperator
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)} (hU : IsOpen U)
    {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (r : ℕ) :
    let L := fun s x => rawBundleConnLap g ((LeviCivita g).alternating 2) s x -
      metricTwoFormCurvaturePotential g x (s x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ≠ 0 → ∀ j ≤ r,
      let v := τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
      metricExteriorInnerAt g z.2 v v ≤ A * Real.exp (-e z.1 z.2 / τ z.1) := by
  classical
  let cov := (LeviCivita g).alternating 2
  let K := metricTwoFormCurvaturePotential g
  let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
  let B := fun p => gaussianConjugatedConnLap g cov K (e p) (τ p)
  let a := fun j p => ((B p)^[j]) (σ p)
  have ha (j : ℕ) : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, a j z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U :=
    contMDiffOn_iterate_gaussianConjugatedConnLap_partial g cov K K.contMDiff hU he hτ hσ j
  let f := fun j (z : P × M) => metricExteriorInnerAt g z.2 (a j z.1 z.2) (a j z.1 z.2)
  have hf (j : ℕ) : ContinuousOn (f j) C :=
    (contMDiffOn_metricExteriorInnerAt_partial g (ha j) (ha j)).continuousOn.mono hCU
  choose D hD using fun j : Fin (r + 1) => hC.exists_bound_of_continuousOn (hf j)
  refine ⟨∑ j, max (D j) 0, Finset.sum_nonneg (fun j _ => le_max_right _ _), ?_⟩
  intro z hz ht j hj
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hb : f j z ≤ ∑ j, max (D j) 0 := by
    have h : f j z ≤ D i := (le_abs_self _).trans (by
      simpa only [Real.norm_eq_abs] using hD i z hz)
    exact h.trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun k _ => le_max_right (D k) 0) (Finset.mem_univ i)))
  let S : Set M := {x | (z.1, x) ∈ U}
  have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
  have heS : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) S :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hsS : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => (⟨x, σ z.1 x⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun y => TangentSpace I y [⋀^Fin 2]→L[ℝ] ℝ))) S :=
    hσ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hid := gaussianConjugatedConnLap_iterate_eq g cov K K.contMDiff hS heS hsS
    ht j (hCU hz)
  change τ z.1 ^ (2 * j) • ((L^[j])
    (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2 =
      Real.exp (-e z.1 z.2 / (2 * τ z.1)) • a j z.1 z.2 at hid
  change metricExteriorInnerAt g z.2
    (τ z.1 ^ (2 * j) • ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2)
    (τ z.1 ^ (2 * j) • ((L^[j]) (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2) ≤ _
  rw [hid, metricExteriorInnerAt_smul_left, metricExteriorInnerAt_symm,
    metricExteriorInnerAt_smul_left]
  have hidexp : Real.exp (-e z.1 z.2 / (2 * τ z.1)) *
      Real.exp (-e z.1 z.2 / (2 * τ z.1)) = Real.exp (-e z.1 z.2 / τ z.1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [← mul_assoc, hidexp]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (mul_comm _ _)

/-- A single compact-family bound controls every prescribed finite collection of
rescaled heat-generator powers of a Gaussian section. Time may tend to zero in
the compact parameter family; the bound is independent of its positive value. -/
theorem exists_compact_bound_iterate_twoFormHeatOperator_gaussian
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)} (hU : IsOpen U)
    {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiff IP 𝓘(ℝ, ℝ) ∞ τ)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, σ z.1 z.2⟩ : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ))) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U)
    (he0 : ∀ z ∈ C, 0 ≤ e z.1 z.2) (r : ℕ) :
    let L := fun s x => rawBundleConnLap g ((LeviCivita g).alternating 2) s x -
      metricTwoFormCurvaturePotential g x (s x)
    ∃ A ≥ 0, ∀ z ∈ C, 0 < τ z.1 → ∀ j ≤ r,
      let v := τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
      metricExteriorInnerAt g z.2 v v ≤ A := by
  obtain ⟨A, hA, hb⟩ := exists_compact_gaussian_bound_iterate_twoFormHeatOperator
    g hU he hτ hσ hC hCU r
  refine ⟨A, hA, ?_⟩
  intro z hz ht j hj
  have hle : Real.exp (-e z.1 z.2 / τ z.1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (he0 z hz)) ht.le)
  exact (hb z hz ht.ne' j hj).trans (mul_le_of_le_one_right hA hle)

end IndexTheory
