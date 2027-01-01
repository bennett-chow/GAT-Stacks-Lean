/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.ClosedKernelCore
import RicciFlow.Geometry.Metric.CoreRestriction

/-! # One scalar sequence on the original manifold from retained closed kernels -/
noncomputable section
open Set Manifold DifferentialGeometry
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
universe u
variable {E F H H' M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : ℝ → SmoothRiemannianMetric I M} {a b C : ℝ} {L : Set M}
attribute [local instance] ClosedKernelCore.topology ClosedKernelCore.charted
  ClosedKernelCore.smooth ClosedKernelCore.t2 ClosedKernelCore.compact ClosedKernelCore.connected

/-- The actual retained kernel on the original core, with zero values outside
that core. No global regularity of this zero extension is asserted. -/
def ClosedKernelCore.pullbackKernel (A : ClosedKernelCore.{u} J g a b L C) : KernelFunction M :=
  fun x t y s => by
    classical
    exact if hx : x ∈ A.source then
      if hy : y ∈ A.source then A.kernel (A.core ⟨x, hx⟩).val t (A.core ⟨y, hy⟩).val s else 0
      else 0

/-- On the original source core the scalar sequence is exactly the retained kernel. -/
theorem ClosedKernelCore.pullbackKernel_eq (A : ClosedKernelCore.{u} J g a b L C)
    (x y : A.source) (s t : ℝ) :
    A.pullbackKernel x.val t y.val s = A.kernel (A.core x).val t (A.core y).val s := by
  simp only [ClosedKernelCore.pullbackKernel, dite_eq_left x.property, dite_eq_left y.property]

/-- The scalar extension is nonnegative on the original positive-time-gap domain. -/
theorem ClosedKernelCore.pullbackKernel_nonneg (A : ClosedKernelCore.{u} J g a b L C)
    {s t : ℝ} (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x y : M) :
    0 ≤ A.pullbackKernel x t y s := by
  classical
  unfold ClosedKernelCore.pullbackKernel
  split_ifs with hx hy
  · exact (A.isKernel.positive s t has hst htb _ _).le
  · exact le_rfl
  · exact le_rfl

/-- Every restriction of the same core map represents the same original scalar
kernel sequence; the smaller target image does not select a new kernel. -/
theorem ClosedKernelCore.pullbackKernel_eq_restricted
    (A : ClosedKernelCore.{u} J g a b L C)
    (S : TopologicalSpace.Opens M) (Y : TopologicalSpace.Opens A.N) (hS : S ≤ A.source)
    (d : Diffeomorph I J S Y ∞)
    (hd : ∀ x : S, (d x : A.N) = (A.core ⟨x.val, hS x.property⟩ : A.N))
    (x y : S) (s t : ℝ) :
    A.pullbackKernel x.val t y.val s = A.kernel (d x).val t (d y).val s := by
  rw [hd x, hd y]
  exact A.pullbackKernel_eq ⟨x.val, hS x.property⟩ ⟨y.val, hS y.property⟩ s t

end RicciFlow.Analysis.Heat.Evolving
