/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Topology.Manifold.InverseFunction.ContDiffOn

/-! # A smooth map preserving coframes is a local diffeomorphism

The actual derivative is the composition of the two supplied fiberwise
equivalences. The inverse function theorem therefore applies at every point;
local invertibility is a conclusion, not an additional hypothesis.
-/

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Manifold Set DifferentialGeometry.Topology.Manifold
open scoped Manifold ContDiff
variable {E F L : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup L] [NormedSpace ℝ L]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  [I.Boundaryless] [J.Boundaryless]
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [TopologicalSpace N] [ChartedSpace K N] [IsManifold J ∞ N]

/-- Preserving actual coframes forces a smooth map to be a smooth local
diffeomorphism, even without any global injectivity assumption. -/
theorem isLocalDiffeomorph_of_coframe_pullback
    (f : M → N) (hf : ContMDiff I J ∞ f)
    (theta : ∀ x : M, TangentSpace I x ≃L[ℝ] L)
    (omega : ∀ y : N, TangentSpace J y ≃L[ℝ] L)
    (hcoframe : ∀ x, (omega (f x)).toContinuousLinearMap.comp (mfderiv I J f x) =
      (theta x).toContinuousLinearMap) :
    IsLocalDiffeomorph I J ∞ f := by
  intro x
  let A : E ≃L[ℝ] F := (theta x).trans (omega (f x)).symm
  have hd : mfderiv I J f x = A.toContinuousLinearMap := by
    ext v
    apply (omega (f x)).injective
    change omega (f x) (mfderiv I J f x v) =
      omega (f x) ((omega (f x)).symm (theta x v))
    rw [ContinuousLinearEquiv.apply_symm_apply]
    have hv := congrArg (fun T => T v) (hcoframe x)
    exact hv
  exact isLocalDiffeomorphAt_of_contMDiffOn_of_hasMFDerivAt_equiv f hf.contMDiffOn
    isOpen_univ x (mem_univ x) A
    ((hf.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt.congr_mfderiv hd)
