import DifferentialGeometry.Analysis.Integration.Measure.OpenSubtype

/-! # Scalar integrability on an actual open Riemannian submanifold -/
noncomputable section
open Set Manifold MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance (U : TopologicalSpace.Opens M) : MeasurableSpace U := borel U
private local instance (U : TopologicalSpace.Opens M) : BorelSpace U := ⟨rfl⟩

/-- Integrability on an open submanifold with the restricted metric is exactly
integrability over the same open set for the ambient metric measure. -/
theorem integrable_restrictOpen_iff
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {f : M → ℝ} (hf : Measurable f) :
    let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    Integrable (fun x : U => f x.val)
      (riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U)) ↔
      IntegrableOn f U (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have h := integrable_map_measure
    (μ := riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U))
    (f := (Subtype.val : U → M)) hf.stronglyMeasurable.aestronglyMeasurable
    continuous_subtype_val.measurable.aemeasurable
  rw [map_riemannianVolumeMeasure_restrictOpen g U] at h
  exact h.symm

/-- The restricted metric gives the same integrability on every measurable
portion of the open set, using the literal preimage under inclusion. -/
theorem integrableOn_restrictOpen_iff
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    {f : M → ℝ} (hf : Measurable f) {s : Set M} (hs : MeasurableSet s) :
    letI : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
      (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
    IntegrableOn (fun x : U => f x.val) ((Subtype.val : U → M) ⁻¹' s)
      (riemannianVolumeMeasure (I := I) (M := U) (g.restrictOpen U)) ↔
      IntegrableOn f (s ∩ U) (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (Geometry.isSigmaCompact_of_isOpen I U.isOpen)
  have h := integrable_restrictOpen_iff g U (hf.indicator hs)
  dsimp only at h
  have he : (fun x : U => s.indicator f x.val) =
      ((Subtype.val : U → M) ⁻¹' s).indicator (fun x : U => f x.val) := by
    funext x
    by_cases hx : x.val ∈ s <;> simp [hx]
  rw [he,integrable_indicator_iff (hs.preimage continuous_subtype_val.measurable),
    integrableOn_indicator_iff hs] at h
  exact h

end IndexTheory
