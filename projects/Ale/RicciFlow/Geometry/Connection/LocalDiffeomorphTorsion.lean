/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion

/-! # Torsion of related parallel fields under an actual local diffeomorphism

Local equality of the projected vector fields suffices for Lie bracket
naturality. For fields parallel in their respective actual connections,
this proves torsion naturality without assuming a connection pullback law.
-/

noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology
namespace IsLocalDiffeomorph
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N}

/-- The actual differential preserves the bracket of fields related as
germs. The target fields need only be differentiable at the image point. -/
theorem mfderiv_mlieBracket_of_related_fields [CompleteSpace E]
    (hf : IsLocalDiffeomorph I J ∞ f)
    {x : M} {X Y : ∀ y : M, TangentSpace I y}
    {U V : ∀ y : N, TangentSpace J y}
    (hU : MDifferentiableAt J J.tangent (T% U) (f x))
    (hV : MDifferentiableAt J J.tangent (T% V) (f x))
    (hX : ∀ᶠ y in 𝓝 x, mfderiv I J f y (X y) = U (f y))
    (hY : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Y y) = V (f y)) :
    mfderiv I J f x (VectorField.mlieBracket I X Y x) =
      VectorField.mlieBracket J U V (f x) := by
  have : IsManifold I (minSmoothness ℝ (2 : ℕ∞ω)) M := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have : IsManifold J (minSmoothness ℝ (2 : ℕ∞ω)) N := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hinv (y : M) : (mfderiv I J f y).inverse =
      (hf.mfderivToContinuousLinearEquiv (by simp) y).symm :=
    ContinuousLinearMap.inverse_equiv (hf.mfderivToContinuousLinearEquiv (by simp) y)
  have hXp : VectorField.mpullback I J f U =ᶠ[𝓝 x] X := by
    filter_upwards [hX] with y hy
    simp only [VectorField.mpullback, hinv, ← hy]
    exact (hf.mfderivToContinuousLinearEquiv (by simp) y).symm_apply_apply (X y)
  have hYp : VectorField.mpullback I J f V =ᶠ[𝓝 x] Y := by
    filter_upwards [hY] with y hy
    simp only [VectorField.mpullback, hinv, ← hy]
    exact (hf.mfderivToContinuousLinearEquiv (by simp) y).symm_apply_apply (Y y)
  have hb := VectorField.mpullback_mlieBracket (n := ∞) hU hV (hf x).contMDiffAt (by simp)
  rw [hXp.mlieBracket_vectorField_eq hYp] at hb
  rw [← hb]
  simp only [VectorField.mpullback, hinv]
  exact (hf.mfderivToContinuousLinearEquiv (by simp) x).apply_symm_apply _

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : CompleteSpace F := FiniteDimensional.complete ℝ F

/-- Related fields parallel at the two points have related actual torsion.
Neither a tensor equality nor connection naturality is supplied as a premise. -/
theorem mfderiv_torsion_of_related_parallel_fields (hf : IsLocalDiffeomorph I J ∞ f)
    (D : CovariantDerivative I E (TangentSpace I : M → Type _))
    (D' : CovariantDerivative J F (TangentSpace J : N → Type _))
    {x : M} {X Y : ∀ y : M, TangentSpace I y}
    {U V : ∀ y : N, TangentSpace J y}
    (hX : MDifferentiableAt I I.tangent (T% X) x)
    (hY : MDifferentiableAt I I.tangent (T% Y) x)
    (hU : MDifferentiableAt J J.tangent (T% U) (f x))
    (hV : MDifferentiableAt J J.tangent (T% V) (f x))
    (hrelX : ∀ᶠ y in 𝓝 x, mfderiv I J f y (X y) = U (f y))
    (hrelY : ∀ᶠ y in 𝓝 x, mfderiv I J f y (Y y) = V (f y))
    (hDX : D X x = 0) (hDY : D Y x = 0)
    (hDU : D' U (f x) = 0) (hDV : D' V (f x) = 0) :
    mfderiv I J f x (D.torsion x (X x) (Y x)) =
      D'.torsion (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) := by
  rw [hrelX.self_of_nhds, hrelY.self_of_nhds, D.torsion_apply hX hY,
    D'.torsion_apply hU hV, hDX, hDY, hDU, hDV]
  simp only [zero_apply, sub_self, zero_sub, map_neg]
  rw [hf.mfderiv_mlieBracket_of_related_fields hU hV hrelX hrelY]

end IsLocalDiffeomorph
