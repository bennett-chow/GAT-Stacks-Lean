import Continuation.SignatureGaussianIteration.Iteration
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

omit [T2Space M] [IsManifold IP 1 P] in
private theorem metric_cont (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (σ z.1 z.2)) U) :
    ContinuousOn (fun z => (twoFormMetricData g z.2).inner (σ z.1 z.2) (σ z.1 z.2)) U := by
  have h := contMDiffOn_inner0S_bundle g hσ.alternating_bundle_toMultilinear
    hσ.alternating_bundle_toMultilinear
  simpa only [twoFormMetricData_inner, twoFormTensorAt] using h.continuousOn

/-- One compact parameter family bounds any prescribed finite collection of rescaled
original heat-operator powers, retaining the full Gaussian factor. The constant is
independent of nonzero time, including times approaching zero within the compact family. -/
theorem exists_compact_gaussian_bound_iterate_twoFormHeatOperator
    (g : SmoothRiemannianMetric I M)
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {σ : P → ∀ x, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (σ z.1 z.2)) U)
    {C : Set (P × M)} (hC : IsCompact C) (hCU : C ⊆ U) (r : ℕ) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    (∀ z ∈ U, g.inner z.2 (mgradient I (e z.1) z.2) (mgradient I (e z.1) z.2) =
      2 * e z.1 z.2) →
    let L := fun ψ x => rawBundleConnLap g ((LeviCivita g).alternating 2) ψ x -
      (metricTwoFormCurvaturePotential g) x (ψ x)
    ∃ A ≥ 0, ∀ z ∈ C, τ z.1 ≠ 0 → ∀ j ≤ r,
      let v := τ z.1 ^ (2 * j) • ((L^[j])
        (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2
      (twoFormMetricData g z.2).inner v v ≤ A * Real.exp (-e z.1 z.2 / τ z.1) := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  intro heik
  classical
  let cov := (LeviCivita g).alternating 2
  let K := metricTwoFormCurvaturePotential g
  let L := fun ψ x => rawBundleConnLap g cov ψ x - K x (ψ x)
  let B := fun p => eikonalGaussianConnLap g cov K (e p) (τ p)
  let a := fun j p => ((B p)^[j]) (σ p)
  have ha (j : ℕ) : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun z => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) z.2 (a j z.1 z.2)) U :=
    contMDiffOn_iterate_eikonalGaussianConnLap_partial g cov K K.contMDiff hU he hτ hσ j
  let f := fun j (z : P × M) => (twoFormMetricData g z.2).inner (a j z.1 z.2) (a j z.1 z.2)
  have hf (j : ℕ) : ContinuousOn (f j) C := (metric_cont g (ha j)).mono hCU
  choose D hD using fun j : Fin (r + 1) => hC.exists_bound_of_continuousOn (hf j)
  refine ⟨∑ j, max (D j) 0, Finset.sum_nonneg (fun j _ => le_max_right _ _), ?_⟩
  intro z hz ht j hj
  let i : Fin (r + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
  have hb : f j z ≤ ∑ j, max (D j) 0 := by
    have h : f j z ≤ D i := (Real.le_norm_self _).trans (hD i z hz)
    exact h.trans ((le_max_left _ _).trans (Finset.single_le_sum
      (fun k _ => le_max_right (D k) 0) (Finset.mem_univ i)))
  let V : Set M := {x | (z.1, x) ∈ U}
  have hV : IsOpen V := hU.preimage (continuous_const.prodMk continuous_id)
  have heV : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ (e z.1) V :=
    he.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hsV : ContMDiffOn I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
        (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x (σ z.1 x)) V :=
    hσ.comp (contMDiffOn_const.prodMk contMDiffOn_id) (fun _ hx => hx)
  have hid := eikonalGaussianConnLap_iterate_eq g cov K K.contMDiff hV heV hsV
    (fun x hx => heik (z.1, x) hx) ht j (hCU hz)
  change τ z.1 ^ (2 * j) • ((L^[j])
    (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2 =
      Real.exp (-e z.1 z.2 / (2 * τ z.1)) • a j z.1 z.2 at hid
  change (twoFormMetricData g z.2).inner
    (τ z.1 ^ (2 * j) • ((L^[j])
      (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2)
    (τ z.1 ^ (2 * j) • ((L^[j])
      (fun x => Real.exp (-e z.1 x / (2 * τ z.1)) • σ z.1 x)) z.2) ≤ _
  rw [hid]
  have hsmul (c : ℝ) : (twoFormMetricData g z.2).inner
      (c • a j z.1 z.2) (c • a j z.1 z.2) = c ^ 2 * f j z := by
    simp only [f, MetricFiberData.inner, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring
  have hexp : Real.exp (-e z.1 z.2 / (2 * τ z.1)) ^ 2 =
      Real.exp (-e z.1 z.2 / τ z.1) := by
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hsmul, hexp]
  exact (mul_le_mul_of_nonneg_left hb (Real.exp_pos _).le).trans_eq (mul_comm _ _)

end IndexTheory
