/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.OrthonormalFrame.Atlas

/-! # An actual smooth orthonormal coframe atlas

The existing local orthonormal trivialization theorem constructs an atlas
indexed by its base points. Each chart contains its own index point. No
restriction on transition values is assumed or concluded in this producer.
-/

noncomputable section
open Bundle Set
open scoped Manifold ContDiff
namespace FiberBundle
variable {E F H B : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace B] [ChartedSpace H B]
  (V : B → Type*) [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [TopologicalSpace (TotalSpace F V)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I] [IsContMDiffRiemannianBundle I ∞ F V]

/-- The actual smooth metric vector bundle admits a smooth coframe atlas
indexed by base points, with every point in its own chart. -/
theorem exists_smoothCoframeAtlas :
    ∃ A : SmoothCoframeAtlas I F V B, ∀ x, x ∈ A.domain x := by
  classical
  have hex (x : B) := LinearIsometryEquiv.exists_contMDiff_coframe (I := I) (n := ∞)
    x (linearIsometryEquivAt (F := F) V x)
  choose U hU hx q _ hq using hex
  exact ⟨⟨U, hU, fun x => ⟨x, hx x⟩, q, hq⟩, hx⟩

end FiberBundle
