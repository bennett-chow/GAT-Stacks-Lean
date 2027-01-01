/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Composition preserves equality of finite actual jets -/

set_option autoImplicit false
noncomputable section
open scoped ContDiff
namespace FiniteJetComposition
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- Equal finite jets of the outer maps remain equal after composition with
one Cn coordinate map. This uses the actual finite chain rule. -/
theorem iteratedFDeriv_comp_congr {f g : F → G} {φ : E → F} {x : E} {n k : ℕ}
    (hf : ContDiffAt ℝ n f (φ x)) (hg : ContDiffAt ℝ n g (φ x))
    (hφ : ContDiffAt ℝ n φ x)
    (hjet : ∀ j ≤ n, iteratedFDeriv ℝ j f (φ x) = iteratedFDeriv ℝ j g (φ x))
    (hk : k ≤ n) :
    iteratedFDeriv ℝ k (f ∘ φ) x = iteratedFDeriv ℝ k (g ∘ φ) x := by
  classical
  rw [iteratedFDeriv_comp hf hφ (by exact_mod_cast hk),
    iteratedFDeriv_comp hg hφ (by exact_mod_cast hk)]
  unfold FormalMultilinearSeries.taylorComp
  apply Finset.sum_congr rfl
  intro c _
  unfold FormalMultilinearSeries.compAlongOrderedFinpartition
  change c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length f (φ x)) _ =
    c.compAlongOrderedFinpartition (iteratedFDeriv ℝ c.length g (φ x)) _
  rw [hjet c.length (c.length_le.trans hk)]

end FiniteJetComposition
