/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.RicciSoliton.Defs
import DifferentialGeometry.Geometry.Curvature.RicciRestriction
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # The actual gradient soliton equation on an open restriction

The canonical inclusion transports the actual Ricci and Hessian tensors.
No global equation is inferred from one holding only on an open subset.
-/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M] [I.Boundaryless]

/-- The actual restricted equation is exactly the original tensor equation
on the same open set, with every tangent slot retained. -/
theorem gradientRicciSoliton_restrictOpen_iff
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (U : TopologicalSpace.Opens M) (σ : ℝ) :
    gradientRicciSoliton (g.restrictOpen U)
      (f.comp ⟨Subtype.val, contMDiff_subtype_val (I := I) (U := U)⟩) σ ↔
      ∀ (x : M), x ∈ U → ∀ (v w : TangentSpace I x),
        ricciTensor g x v w + hessFun g f x v w = σ / 2 * g.inner x v w := by
  constructor
  · intro h x hx v w
    change E at v w
    have hh := h ⟨x, hx⟩ v w
    change ricciTensor (g.restrictOpen U) ⟨x, hx⟩ v w +
      hessFun (g.restrictOpen U) (fun y : U => f (y : M)) ⟨x, hx⟩ v w = _ at hh
    erw [Curvature.ricciTensor_restrictOpen, hessFun_restrictOpen_of_contMDiff g U f f.contMDiff,
      SmoothRiemannianMetric.restrictOpen_inner,
      mfderiv_subtype_val_apply, mfderiv_subtype_val_apply] at hh
    exact hh
  · intro h x v w
    change ricciTensor (g.restrictOpen U) x v w +
      hessFun (g.restrictOpen U) (fun y : U => f (y : M)) x v w = _
    erw [Curvature.ricciTensor_restrictOpen, hessFun_restrictOpen_of_contMDiff g U f f.contMDiff,
      SmoothRiemannianMetric.restrictOpen_inner,
      mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]
    exact h x x.property v w
end DifferentialGeometry.Geometry
