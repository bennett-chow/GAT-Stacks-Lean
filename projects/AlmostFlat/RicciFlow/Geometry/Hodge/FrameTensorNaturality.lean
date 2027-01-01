/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameMeanChange
import RicciFlow.Geometry.Hodge.FrameMeanPullback
import RicciFlow.Geometry.Hodge.FrameSynthesisChange

/-! # Actual tensor mean naturality in every input and output slot -/

noncomputable section
open Bundle
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {ι κ : Type*}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable (g : SmoothRiemannianMetric I M)
  (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
  (hXframe : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
  (hXorth : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)

/-- The genuine tensor mean is unchanged when actual orthonormal output fields
and actual scalar components undergo the same constant change. -/
theorem frameTensorMeanProjection_change_frame
    (Y : κ → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
    (hYorth : ∀ x i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0)
    (A : κ → ι → ℝ) (hY : ∀ i x, Y i x = ∑ j, A i j • X j x)
    (α : ι → DifferentialForm I M 2) :
    frameTensorMeanProjection g Y hYframe hYorth (fun i => ∑ j, A i j • α j) =
      frameTensorMeanProjection g X hXframe hXorth α := by
  unfold frameTensorMeanProjection
  simp only [← frameMeanProjection_change_frame g X Y hXframe hXorth hYframe hYorth A hY,
    map_sum, map_smul]
  exact frameTensor_change_frame g X Y hXorth hYframe hYorth A hY _

variable [I.Boundaryless]

/-- Genuine isometric pullback intertwines the actual tensor mean in its
output and both input tangent slots. -/
theorem mfderiv_frameTensorMeanProjection_pullback
    (Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (hYframe : IsLocalFrameOn I E ∞ (fun i x => Y i x) Set.univ)
    (hYorth : ∀ x i j, g.inner x (Y i x) (Y j x) = if i = j then 1 else 0)
    (Φ : M ≃ₘ⟮I, I⟯ M)
    (hmetric : ∀ x v w,
      g.inner (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) = g.inner x v w)
    (hXY : ∀ i x, mfderiv I I Φ x (X i x) = Y i (Φ x))
    (α : ι → DifferentialForm I M 2) (x : M) (v w : TangentSpace I x) :
    mfderiv I I Φ x
      (frameTensorMeanProjection g X hXframe hXorth (fun i => pullback Φ Φ.contMDiff (α i))
        x v w) =
      frameTensorMeanProjection g Y hYframe hYorth α (Φ x)
        (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  unfold frameTensorMeanProjection
  simp only [frameMeanProjection_pullback g X Y hXframe hXorth hYframe hYorth Φ hmetric hXY]
  exact mfderiv_frameTensor_pullback X Y Φ Φ.contMDiff hXY _ x v w

end DifferentialGeometry.Geometry.Hodge.Frame
