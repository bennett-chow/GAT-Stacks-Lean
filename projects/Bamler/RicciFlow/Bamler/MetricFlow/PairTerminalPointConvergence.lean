/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TerminalPointConvergence
import RicciFlow.Bamler.MetricFlow.SingletonConjugateFlow
import RicciFlow.Bamler.MetricFlow.ConjugateFlowConvergence
/-! # Terminal points of convergent pairs
If every terminal slice is a singleton, the distinguished measures are precisely
the terminal conjugate heat kernels. Pair convergence therefore gives point convergence.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlowPair
open MetricFlow MetricFlow.Correspondence
variable {I : Option ℕ → Set ℝ} {A J : Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
    {C : Correspondence.{u, v} (fun o => (P o).flow) A}
/-- Compact pair convergence gives actual point convergence of singleton terminal slices,
in the same correspondence and with the same retained set. -/
theorem ConvergesWithinOnCompacts.pointConvergesWithin_of_singleton_terminal
    (h : ConvergesWithinOnCompacts P C J) {T : ℝ}
    (hT : ∀ o, IsGreatest (P o).times T)
    (hsub : ∀ o, Subsingleton ((P o).flow.Slice ⟨T, (hT o).1⟩))
    (x : ∀ o, (P o).flow.Slice ⟨T, (hT o).1⟩) :
    C.PointConvergesWithin (fun o => ⟨T, (hT o).1⟩) x J := by
  have he (o) : (P o).conjugate = (P o).flow.conjugateHeatKernelOfGreatest (hT o) (x o) := by
    let := hsub o
    apply ConjugateHeatFlow.ext
    intro s
    apply Subtype.ext
    exact ((P o).conjugate.probability_eq_kernel_of_subsingleton ⟨T, (hT o).1⟩
      (x o) s ((hT o).2 s.2)).trans
      ((P o).flow.conjugateHeatKernelOfGreatest_probability (hT o) (x o) s).symm
  have hflows : (fun o => (P o).conjugate) =
      (fun o => (P o).flow.conjugateHeatKernelOfGreatest (hT o) (x o)) := funext he
  have hconv := h.conjugateFlowConvergesWithinOnCompacts
  exact C.pointConvergesWithin_of_terminalKernel_converges hT x (hflows ▸ hconv)
end Bamler.MetricFlowPair
