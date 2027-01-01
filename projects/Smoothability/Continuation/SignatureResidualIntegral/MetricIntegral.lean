import Continuation.SignatureInputMetric.CompactDisk
import Continuation.SignatureVolumeIntegral.Volume
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Integrability and bounds for the original two-form energy and original metric volume. -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry MeasureTheory
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
private local instance : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
    (Module.finBasis ℝ E)).finiteDimensional_of_finite

/-- Every continuous original two-form section has integrable original tensor energy
on a compact manifold for the original partition-defined Riemannian volume. -/
theorem integrable_twoFormMetric_self (g : SmoothRiemannianMetric I M)
    {σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : Continuous (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
      (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x (σ x))) :
    Integrable (fun x => (twoFormMetricData g x).inner (σ x) (σ x))
      (riemannianVolumeMeasure I M g) := by
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  have hc := (continuous_twoFormMetric_self_totalSpace g).comp hσ
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- A pointwise bound for the original tensor energy integrates against the unchanged
metric volume, with the exact total-volume factor and no replacement Hilbert norm. -/
theorem integral_twoFormMetric_self_le_of_pointwise (g : SmoothRiemannianMetric I M)
    {σ : ∀ x : M, TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : Continuous (fun x => TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ)
      (E := fun x => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) x (σ x)))
    (B : ℝ) (hB : ∀ x, (twoFormMetricData g x).inner (σ x) (σ x) ≤ B) :
    (∫ x, (twoFormMetricData g x).inner (σ x) (σ x) ∂riemannianVolumeMeasure I M g) ≤
      B * (riemannianVolumeMeasure I M g univ).toReal := by
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  calc
    _ ≤ ∫ _ : M, B ∂riemannianVolumeMeasure I M g :=
      integral_mono (integrable_twoFormMetric_self g hσ) (integrable_const B) hB
    _ = B * (riemannianVolumeMeasure I M g univ).toReal := by
      rw [integral_const, smul_eq_mul, mul_comm]
      rfl

end IndexTheory
