/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Topology.MetricSpace.Equicontinuity

/-!
# Strong convergence from a Hilbert basis

A uniform operator bound extends convergence on basis vectors through their
dense linear span to strong convergence everywhere.
-/

noncomputable section
open Set Filter Topology

namespace HilbertBasis
variable {𝕜 ι X Y : Type*} [RCLike 𝕜] [NormedAddCommGroup X] [InnerProductSpace 𝕜 X]
  [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

/-- Uniformly bounded linear maps converge strongly if they converge on a Hilbert basis. -/
theorem tendsto_of_uniform_bound (b : HilbertBasis ι 𝕜 X)
    (A : ℕ → X →L[𝕜] Y) (T : X →L[𝕜] Y) (C : ℝ) (hA : ∀ j, ‖A j‖ ≤ C)
    (hb : ∀ i, Tendsto (fun j => A j (b i)) atTop (𝓝 (T (b i)))) (x : X) :
    Tendsto (fun j => A j x) atTop (𝓝 (T x)) := by
  have hequi : Equicontinuous (fun j x => A j x) :=
    Metric.equicontinuous_of_continuity_modulus (fun r => C * r)
      (by simpa using (tendsto_id : Tendsto (fun r : ℝ => r) (𝓝 0) (𝓝 0)).const_mul C)
      _ (fun x y j => by
        rw [dist_eq_norm, ← map_sub, dist_eq_norm]
        exact ((A j).le_opNorm (x - y)).trans
          (mul_le_mul_of_nonneg_right (hA j) (norm_nonneg _)))
  have hclosed := hequi.isClosed_setOfPred_tendsto (l := atTop) T.continuous
  have hspan : (Submodule.span 𝕜 (Set.range b) : Set X) ⊆
      {x | Tendsto (fun j => A j x) atTop (𝓝 (T x))} := by
    intro y hy
    refine Submodule.span_induction (p := fun y _ => Tendsto (fun j => A j y) atTop (𝓝 (T y)))
      ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨i, rfl⟩
      exact hb i
    · simpa only [map_zero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : Y)) atTop (𝓝 0))
    · intro u v _ _ hu hv
      simpa only [map_add] using hu.add hv
    · intro c u _ hu
      simpa only [map_smul] using hu.const_smul c
  have hdense : closure (Submodule.span 𝕜 (Set.range b) : Set X) = Set.univ := by
    change closure (Submodule.span 𝕜 (Set.range b) : Set X) =
      (↑(⊤ : Submodule 𝕜 X) : Set X)
    simpa only [Submodule.topologicalClosure_coe] using congrArg SetLike.coe b.dense_span
  exact closure_minimal hspan hclosed (hdense ▸ Set.mem_univ x)
end HilbertBasis
