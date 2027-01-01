import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype

/-! # Integrals on an actual open Riemannian submanifold -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Integration over the literal preimage in an open submanifold equals the
ambient integral over its intersection with the open set, for the actual
restricted Riemannian metric. -/
theorem setIntegral_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (f : M → F) (s : Set M) :
    let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    (∫ x : U in (Subtype.val : U → M) ⁻¹' s, f x.val
      ∂riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U)) =
      ∫ x in s ∩ U, f x ∂riemannianVolumeMeasure (I := I) (M := M) g := by
  let _ : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have he : MeasurableEmbedding (Subtype.val : U → M) :=
    U.isOpenEmbedding'.measurableEmbedding
  rw [← Measure.restrict_restrict' U.isOpen.measurableSet,
    ← map_riemannianVolumeMeasure_restrictOpen g U,he.setIntegral_map]

end IndexTheory
