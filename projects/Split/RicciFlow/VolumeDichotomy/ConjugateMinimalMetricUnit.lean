/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.LocalSignCanonical

/-! # Unit canonical metric scaling -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- Unit rescaling is the literal canonical metric, with no changed time. -/
theorem localSignScaledMetric_unit_eq (hn : normalizedGradientRicciSoliton g f) (t : ℝ) :
    localSignScaledMetric hn 1 zero_lt_one t = scalarCanonicalMetric hn t := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  simp only [localSignScaledMetric,scaleMetric_inner,div_one,one_mul]

end RicciFlow.VolumeDichotomy
