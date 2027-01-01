import DifferentialGeometry.Geometry.Measure.OpenSubtypeVolume
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! # Bochner integration on an open Riemannian submanifold -/
noncomputable section
open Set MeasureTheory TopologicalSpace Manifold
open DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Measure
variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : Opens M) : MeasurableSpace U := borel U
private local instance (U : Opens M) : BorelSpace U := ⟨rfl⟩
omit [T2Space M] in
private theorem openSubtypeSigmaCompact (I : ModelWithCorners ℝ E H)
    (U : Opens M) : SigmaCompactSpace U := by
  let : ProperSpace E := FiniteDimensional.proper ℝ E
  let : SecondCountableTopology H := I.secondCountableTopology
  let : SecondCountableTopology M := ChartedSpace.secondCountable_of_sigmaCompact H M
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  infer_instance

/-- The volume integral on an open submanifold is the corresponding restricted ambient
integral, under the canonical inclusion and restricted Riemannian metric. -/
theorem integral_restrictOpen {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (g : SmoothRiemannianMetric I M) (U : Opens M) (f : M → G) :
    let _ : SigmaCompactSpace U := openSubtypeSigmaCompact I U
    (∫ x : U, f x ∂riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U)) =
      ∫ x in (U : Set M), f x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  intro _
  have hv : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpen.isOpenEmbedding_subtypeVal.measurableEmbedding (mα := borel U)
  rw [← riemannianVolumeMeasure_map_restrictOpen g U]
  exact (hv.integral_map f).symm

end DifferentialGeometry.Geometry.Measure

end
