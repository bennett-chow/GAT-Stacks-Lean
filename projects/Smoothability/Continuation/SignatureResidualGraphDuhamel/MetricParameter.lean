import Continuation.SignatureJointBounds.MetricRegularity
import Continuation.SignatureExteriorEnergy.MetricPairing

/-! # Exterior metric pairings of parameter-dependent forms -/
noncomputable section
open Bundle Manifold DifferentialGeometry ContinuousAlternatingMap
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) := tangentSpaceNormedSpace x

/-- The exterior pairing of two jointly smooth families of forms is jointly
smooth, on the same parameter-and-point domain. -/
theorem contMDiffOn_metricExteriorInnerAt_partial {k : ℕ}
    (g : SmoothRiemannianMetric I M) {U : Set (P × M)}
    {α β : P → ∀ x, TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ}
    (hα : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, α z.1 z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) U)
    (hβ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, E [⋀^Fin k]→L[ℝ] ℝ)) ∞
      (fun z => (⟨z.2, β z.1 z.2⟩ : TotalSpace (E [⋀^Fin k]→L[ℝ] ℝ)
        (fun x => TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ))) U) :
    ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞
      (fun z => metricExteriorInnerAt g z.2 (α z.1 z.2) (β z.1 z.2)) U := by
  have h := contMDiffOn_inner0S_bundle g hα.alternating_bundle_toMultilinear
    hβ.alternating_bundle_toMultilinear
  apply (contMDiffOn_const (c := (k.factorial : ℝ)⁻¹)).mul h |>.congr
  intro z _
  change _ = (k.factorial : ℝ)⁻¹ * inner0S g z.2 k
    (α z.1 z.2).toContinuousMultilinearMap (β z.1 z.2).toContinuousMultilinearMap
  rw [inner0S_eq_factorial_mul_metricExteriorInnerAt, ← mul_assoc,
    inv_mul_cancel₀ (by exact_mod_cast k.factorial_ne_zero), one_mul]

end IndexTheory
