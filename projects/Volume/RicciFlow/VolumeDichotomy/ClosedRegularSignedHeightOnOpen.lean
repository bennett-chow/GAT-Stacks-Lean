/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSignedChartLocalTranslations
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # Restricting the parallel unit height on a regular slice -/
noncomputable section
open Set TopologicalSpace DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [I.Boundaryless] in
private theorem normGradSqOnOpen (g : SmoothRiemannianMetric I M) (U : Opens M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : U) :
    normGradSqFun (g.restrictOpen U) (f ∘ Subtype.val) x = normGradSqFun g f x.val := by
  have hgrad := gradFun_restrictOpen g U f x (hf.mdifferentiable (by simp) x.val)
  rw [mfderiv_subtype_val_apply] at hgrad
  simp only [normGradSqFun_def, SmoothRiemannianMetric.restrictOpen_inner]
  exact congrArg₂ (fun a b => g.inner x.val a b) hgrad hgrad

/-- The actual height on an arbitrary chart neighborhood is unit and affine
whenever its equations on the full open chart hold. Both equations use the
induced metric and the literal restriction of the same function. -/
theorem closedLine_rigidity_on_chart_open (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (rigid : ∀ x : (⊤ : Opens M),
      normGradSqFun (g.restrictOpen ⊤) (f ∘ Subtype.val) x = 1 ∧
      hessTensorAt (g.restrictOpen ⊤) (f ∘ Subtype.val) x = 0)
    (U : Opens M) (x : U) :
    normGradSqFun (g.restrictOpen U) (f ∘ Subtype.val) x = 1 ∧
      hessTensorAt (g.restrictOpen U) (f ∘ Subtype.val) x = 0 := by
  let y : (⊤ : Opens M) := ⟨x.val, mem_univ _⟩
  refine ⟨(normGradSqOnOpen g U f hf x).trans
    ((normGradSqOnOpen g ⊤ f hf y).symm.trans (rigid y).1), ?_⟩
  apply ContinuousMultilinearMap.ext
  intro v
  have hv : v = vec2 (I := I) (v 0) (v 1) := by funext i; fin_cases i <;> rfl
  rw [hv]
  change hessFun (g.restrictOpen U) (fun z : U => f z.val) x (v 0) (v 1) = 0
  have e := congrArg (fun A => A (vec2 (I := I)
    (show TangentSpace I y from v 0) (show TangentSpace I y from v 1))) (rigid y).2
  change hessFun (g.restrictOpen ⊤) (fun z : (⊤ : Opens M) => f z.val) y (v 0) (v 1) = 0 at e
  have topEq := hessFun_restrictOpen_of_contMDiff g ⊤ f hf y
    (show TangentSpace I y from v 0) (show TangentSpace I y from v 1)
  rw [mfderiv_subtype_val_apply (I := I) ⊤ y, mfderiv_subtype_val_apply (I := I) ⊤ y] at topEq
  rw [hessFun_restrictOpen_of_contMDiff g U f hf,
    mfderiv_subtype_val_apply (I := I) U x, mfderiv_subtype_val_apply (I := I) U x]
  exact topEq.symm.trans e

end RicciFlow.VolumeDichotomy
