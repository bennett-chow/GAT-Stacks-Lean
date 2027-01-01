/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Hodge.FrameEndomorphism
import DifferentialGeometry.Tensor.Exterior.Pullback

/-! # Actual pullback and frame synthesis

The derivative of the smooth base map relates the supplied fields. Actual
scalar pullback then intertwines both endomorphism and bilinear synthesis.
These identities require neither an isometry nor an invertible base map.
-/

noncomputable section
open Bundle ContinuousLinearMap
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.Geometry.Hodge.Frame
open DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {ι : Type*}

/-- Actual form pullback takes coefficients in derivative-related fields
to the original coefficients composed with the base map. -/
theorem formCoefficient_pullback
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : N → Type _)⟯)
    (f : M → N) (hf : ContMDiff I I ∞ f)
    (hXY : ∀ i x, mfderiv I I f x (X i x) = Y i (f x))
    {k : ℕ} (α : DifferentialForm I N k) (v : Fin k → ι) (x : M) :
    formCoefficient X (pullback f hf α) v x = formCoefficient Y α v (f x) := by
  change α (f x) (fun j => mfderiv I I f x (X (v j) x)) =
    α (f x) (fun j => Y (v j) (f x))
  simp only [hXY]

variable [FiniteDimensional ℝ E] [T2Space M] [T2Space N] [Fintype ι]

/-- The actual derivative intertwines endomorphism synthesis from pulled-back
scalar one-forms in derivative-related output fields. -/
theorem mfderiv_frameEndomorphism_pullback
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : N → Type _)⟯)
    (f : M → N) (hf : ContMDiff I I ∞ f)
    (hXY : ∀ i x, mfderiv I I f x (X i x) = Y i (f x))
    (α : ι → DifferentialForm I N 1) (x : M) (v : TangentSpace I x) :
    mfderiv I I f x (frameEndomorphism X (fun i => pullback f hf (α i)) x v) =
      frameEndomorphism Y α (f x) (mfderiv I I f x v) := by
  rw [frameEndomorphism_apply, map_sum, frameEndomorphism_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hXY]
  rfl

/-- The actual derivative intertwines all three slots of the synthesized
bilinear tensor under genuine smooth scalar pullback. -/
theorem mfderiv_frameTensor_pullback
    (X : ι → Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (Y : ι → Cₛ^∞⟮I; E, (TangentSpace I : N → Type _)⟯)
    (f : M → N) (hf : ContMDiff I I ∞ f)
    (hXY : ∀ i x, mfderiv I I f x (X i x) = Y i (f x))
    (α : ι → DifferentialForm I N 2) (x : M) (v w : TangentSpace I x) :
    mfderiv I I f x (frameTensor X (fun i => pullback f hf (α i)) x v w) =
      frameTensor Y α (f x) (mfderiv I I f x v) (mfderiv I I f x w) := by
  rw [frameTensor_apply, map_sum, frameTensor_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, hXY]
  congr 1
  change α i (f x) (fun j => mfderiv I I f x (![v, w] j)) =
    α i (f x) ![mfderiv I I f x v, mfderiv I I f x w]
  congr 1
  ext j
  fin_cases j <;> rfl

end DifferentialGeometry.Geometry.Hodge.Frame
