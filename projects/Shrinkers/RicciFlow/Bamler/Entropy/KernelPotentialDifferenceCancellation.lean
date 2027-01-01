/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.KernelPotentialDifference
import RicciFlow.Geometry.Operator.Gradient.Affine

/-! # Cancelling the common base pole in two potential-difference tests -/

set_option autoImplicit false
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Operator
open RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]

/-- The common base potential cancels exactly. The remaining Nash term
is constant in space and retains the source's base backward-time factor. -/
theorem kernelPotentialDifference_sub_eq
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T U V r s : ℝ) (p q z x : M) :
    kernelPotentialDifference g K T U r p q s x -
      kernelPotentialDifference g K T V r p z s x =
        (U - s) * kernelPotential g K s U q x - (V - s) * kernelPotential g K s V z x -
          (pointedNashEntropy g K (U - r ^ 2) U q -
            pointedNashEntropy g K (V - r ^ 2) V z) * (T - s) := by
  unfold kernelPotentialDifference
  ring

/-- The gradient energy of the difference of two actual tests is exactly
that of the difference of the scaled potentials. The base pole and Nash
anchor scale need no extra physical-time assumptions for this cancellation. -/
theorem normGradSq_kernelPotentialDifference_sub_eq
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M}
    {a b s U V : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hsU : s < U) (hsV : s < V) (hUb : U ≤ b) (hVb : V ≤ b)
    (T r : ℝ) (p q z x : M) :
    normGradSqFun (g s) (fun y => kernelPotentialDifference g K T U r p q s y -
      kernelPotentialDifference g K T V r p z s y) x =
        normGradSqFun (g s) (fun y => (U - s) * kernelPotential g K s U q y -
          (V - s) * kernelPotential g K s V z y) x := by
  have hf : MDifferentiableAt I 𝓘(ℝ)
      (fun y => (U - s) * kernelPotential g K s U q y -
        (V - s) * kernelPotential g K s V z y) x :=
    (mdifferentiableAt_const.mul
      ((kernelPotential_contMDiff hK has hsU hUb q).mdifferentiableAt (by simp))).sub
      (mdifferentiableAt_const.mul
        ((kernelPotential_contMDiff hK has hsV hVb z).mdifferentiableAt (by simp)))
  simp_rw [kernelPotentialDifference_sub_eq]
  exact normGradSqFun_sub_const (g s) hf _

end RicciFlow.Bamler.Entropy
