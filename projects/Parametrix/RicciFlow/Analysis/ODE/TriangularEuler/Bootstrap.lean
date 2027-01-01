/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.ODE.TriangularEuler.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-! # Same-interval smooth bootstrap for actual nonlinear Green solutions -/
noncomputable section
open Set
open scoped ContDiff
namespace TriangularEuler
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- A continuous actual Green fixed point is smooth on its original open
interval when the nonlinear forcing is smooth at every point of its graph.
The induction gains a derivative without ever shrinking that interval. -/
theorem contDiffOn_of_eq_green {a b : ℝ} (ha : a < 0) (hb : 0 < b)
    {V : ℝ → E × E × E} {Ψ : ℝ → E × E × E → E × E × E}
    (hV : ContinuousOn V (Ioo a b))
    (hΨ : ∀ s ∈ Ioo a b,
      ContDiffAt ℝ ∞ (fun p : ℝ × (E × E × E) => Ψ p.1 p.2) (s, V s))
    (heq : EqOn V (green (fun s => Ψ s (V s))) (Ioo a b)) :
    ContDiffOn ℝ ∞ V (Ioo a b) := by
  rw [contDiffOn_infty]
  intro n
  induction n with
  | zero => exact contDiffOn_zero.mpr hV
  | succ n ih =>
    have hforce : ContDiffOn ℝ n (fun s => Ψ s (V s)) (Ioo a b) := by
      intro s hs
      exact ((hΨ s hs).of_le (by simp)).comp_contDiffWithinAt s
        (contDiffWithinAt_id.prodMk (ih s hs))
    exact (contDiffOn_green_succ_Ioo n ha hb hforce).congr heq

end TriangularEuler
