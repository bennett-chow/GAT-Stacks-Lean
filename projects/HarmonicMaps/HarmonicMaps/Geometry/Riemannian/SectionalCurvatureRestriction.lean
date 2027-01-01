/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Geometry.Curvature.Naturality.OpenRestriction
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature

/-! # Sectional curvature under an open restriction

The same metric curvature is transported by the actual inclusion differential,
including degenerate vector pairs. No component or completeness assumption enters.
-/
noncomputable section
open Bundle Set DifferentialGeometry
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

namespace Riemannian

/-- Sectional curvature is unchanged by restriction to an open source;
the comparison uses the differential of the actual inclusion. -/
theorem sectionalCurvature_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (x : U) (v w : TangentSpace I x) :
    sectionalCurvature (g.restrictOpen U) x v w =
      sectionalCurvature g (x : M)
        (mfderiv I I (Subtype.val : U → M) x v)
        (mfderiv I I (Subtype.val : U → M) x w) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : IsManifold I 1 M := IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
  let : IsManifold I 1 U := IsManifold.of_le (I := I) (M := U) (n := ∞) (by decide)
  rw [sectionalCurvature_eq_metricRm04StandardAt_div,
    sectionalCurvature_eq_metricRm04StandardAt_div,
    Curvature.metricRm04StandardAt_restrictOpen]
  simp only [mfderiv_subtype_val_apply, SmoothRiemannianMetric.restrictOpen_inner]

end Riemannian
end DifferentialGeometry.Geometry

end
