import Continuation.SignatureTensorL2.Hilbert
import Continuation.SignatureTensorL2.MixedSections
import Continuation.SignatureAlternatingSections.Sections
import Continuation.DeterminantCurvature.Tensor.Exterior.DifferentialForm

/-! Original smooth differential-form embedding into the original tensor L2 completion. -/
noncomputable section
open Bundle Manifold MeasureTheory
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Integral.L2
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x
variable (g : SmoothRiemannianMetric I M) {k : ℕ}
/-- The canonical embedding of smooth differential forms into covariant tensors. -/
def smoothFormToTensor : DifferentialForm I M k →ₗ[ℝ] SmoothCcTensor g 0 k where
  toFun α :=
    { toSection := MixedSection.fromMultilinearSection ∞ (AlternatingSection.toMultilinearSection α)
      hasCompactSupport := HasCompactSupport.of_compactSpace _ }
  map_add' α β := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    ext D v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) •
        ((α x) v + (β x) v) =
      (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • (α x) v +
        (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • (β x) v
    exact smul_add _ _ _
  map_smul' c α := by
    apply SmoothCcTensor.ext
    apply ContMDiffSection.ext
    intro x
    ext D v
    change (MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • (c • (α x) v) =
      c • ((MixedSection.eval₀ (F := E) (E := TangentSpace I) x D) • (α x) v)
    exact smul_comm _ _ _

end IndexTheory.Analysis
