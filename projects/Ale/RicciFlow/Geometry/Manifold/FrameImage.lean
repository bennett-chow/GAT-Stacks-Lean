/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Metric.Basic
import DifferentialGeometry.Bundle.LocalFramePullback

/-! # Genuine derivative images of smooth tangent frames -/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]
  {ι : Type*}

/-- Smooth fields that are the actual derivative images of a full smooth
tangent frame under a diffeomorphism form a full smooth tangent frame. -/
theorem isLocalFrameOn_of_mfderiv_eq
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : ι → Cₛ^∞⟮J; F, (TangentSpace J : N → Type _)⟯)
    (hX : IsLocalFrameOn I E ∞ (fun i x => X i x) Set.univ)
    (Φ : M ≃ₘ⟮I, J⟯ N)
    (hXY : ∀ i x, mfderiv I J Φ x (X i x) = Y i (Φ x)) :
    IsLocalFrameOn J F ∞ (fun i x => Y i x) Set.univ := by
  have hp := hX.pushforward Φ
  have he := hp.congr (s' := fun i y => Y i y) (by
    intro i y _
    exact (hXY i (Φ.symm y)).trans
      (congrArg (fun z : N => (Y i z : F)) (Φ.apply_symm_apply y)))
  exact he.mono (fun y _ => ⟨Φ.symm y, Set.mem_univ _, Φ.apply_symm_apply y⟩)

/-- Actual metric preservation and surjectivity transport orthonormality of
derivative-related fields, with no finite-dimensional or spanning hypothesis. -/
theorem orthonormalFrame_of_mfderiv_isometry [DecidableEq ι]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N)
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : ι → Cₛ^∞⟮J; F, (TangentSpace J : N → Type _)⟯)
    (hX : ∀ x i j, g.inner x (X i x) (X j x) = if i = j then 1 else 0)
    (f : M → N) (hs : Function.Surjective f)
    (hmetric : ∀ x v w,
      h.inner (f x) (mfderiv I J f x v) (mfderiv I J f x w) = g.inner x v w)
    (hXY : ∀ i x, mfderiv I J f x (X i x) = Y i (f x)) :
    ∀ y i j, h.inner y (Y i y) (Y j y) = if i = j then 1 else 0 := by
  intro y i j
  obtain ⟨x, rfl⟩ := hs y
  rw [← hXY, ← hXY, hmetric, hX]

end DifferentialGeometry
