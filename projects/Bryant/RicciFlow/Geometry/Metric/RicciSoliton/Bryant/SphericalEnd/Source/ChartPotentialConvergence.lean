/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ConvergenceChart

/-! # Passage from logarithmic density to normalized Perelman potential

The time normalization in Perelman's potential is common to all source flows
of the fixed physical dimension. Subtraction from a fixed function preserves
every compact derivative error exactly.
-/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff
namespace Bamler.MetricFlow.SmoothConvergence

/-- Subtracting the sequence from a fixed function preserves smooth compact
convergence. The coordinate derivative seminorms of the differences are equal. -/
theorem CInfLocConvergesOn.const_sub {d : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] {U : Set (ℝ × M)}
    {F : ℕ → ℝ × M → ℝ} {f : ℝ × M → ℝ} (h : CInfLocConvergesOn (n := d) U F f)
    (b : ℝ × M → ℝ) :
    CInfLocConvergesOn (n := d) U (fun n z => b z - F n z) (fun z => b z - f z) := by
  constructor
  · rw [Metric.tendstoLocallyUniformlyOn_iff]
    intro ε hε x hx
    obtain ⟨V,hV,hev⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp h.1 ε hε x hx
    refine ⟨V,hV,hev.mono ?_⟩
    intro n hn y hy
    simpa only [Real.dist_eq, sub_sub_sub_cancel_left, abs_sub_comm (F n y) (f y)] using hn y hy
  · intro c hc L hL hLU m ε hε
    obtain ⟨N,hN⟩ := h.2 c hc L hL hLU m ε hε
    refine ⟨N,fun n hn k hk y hy => ?_⟩
    have hdiff : (fun z => (b (c.symm z) - F n (c.symm z)) - (b (c.symm z) - f (c.symm z))) =
        -(fun z => F n (c.symm z) - f (c.symm z)) := by
      ext z
      simp only [Pi.neg_apply]
      abel
    change ‖iteratedFDeriv ℝ k _ y‖ ≤ ε
    rw [hdiff, iteratedFDeriv_neg_apply, norm_neg]
    exact hN n hn k hk y hy

end Bamler.MetricFlow.SmoothConvergence
