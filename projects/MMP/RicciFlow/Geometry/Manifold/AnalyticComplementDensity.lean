/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.Topology.Connected.Clopen

/-!
# Density of a nonempty locally analytic complement

The interior of the deleted set is closed: at each of its closure points,
the analytic identity principle on a smaller coordinate ball forces every
defining function to vanish. Preconnectedness then rules out that interior.
The argument uses the existing chart topology and includes dimension zero.
-/

open Set Filter Metric
open scoped Topology

namespace Manifold

set_option backward.isDefEq.respectTransparency false in
/-- A nonempty open complement of a locally finitely defined analytic set is dense
on a preconnected manifold, without assuming a nonzero defining function at each point. -/
theorem dense_open_of_locally_analytic_complement
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [PreconnectedSpace M]
    (O : TopologicalSpace.Opens M) (hO : (O : Set M).Nonempty)
    (hlocal : ∀ c : M, ∃ (U : Set E), IsOpen U ∧
      extChartAt 𝓘(ℝ, E) c c ∈ U ∧ U ⊆ (extChartAt 𝓘(ℝ, E) c).target ∧
      ∃ (n : ℕ) (f : Fin n → E → ℂ), (∀ i, AnalyticOnNhd ℂ (f i) U) ∧
        ∀ z ∈ U, (extChartAt 𝓘(ℝ, E) c).symm z ∈ O ↔ ∃ i, f i z ≠ 0) :
    Dense (O : Set M) := by
  classical
  let A : Set M := (O : Set M)ᶜ
  have hclosed : IsClosed (interior A) := by
    apply isClosed_of_closure_subset
    intro c hc
    obtain ⟨U, hU, hcU, htarget, n, f, hf, hpres⟩ := hlocal c
    let φ := extChartAt 𝓘(ℝ, E) c
    obtain ⟨r, hr, hballU⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hcU)
    have hB : φ ⁻¹' ball (φ c) r ∈ 𝓝 c :=
      (continuousAt_extChartAt c).preimage_mem_nhds (ball_mem_nhds _ hr)
    have hS : φ.source ∈ 𝓝 c :=
      (isOpen_extChartAt_source c).mem_nhds (mem_extChartAt_source c)
    obtain ⟨x, hxA, hxB, hxS⟩ :=
      ((mem_closure_iff_frequently.mp hc).and_eventually (inter_mem hB hS)).exists
    have hnearA : φ.symm ⁻¹' interior A ∈ 𝓝 (φ x) := by
      apply (continuousAt_extChartAt_symm' hxS).preimage_mem_nhds
      rw [φ.left_inv hxS]
      exact isOpen_interior.mem_nhds hxA
    have hzero (i : Fin n) : EqOn (f i) 0 (ball (φ c) r) := by
      apply ((hf i).mono hballU).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected hxB
      filter_upwards [isOpen_ball.mem_nhds hxB, hnearA] with z hz hzA
      change f i z = 0
      by_contra hne
      exact (show φ.symm z ∉ O from interior_subset hzA)
        ((hpres z (hballU hz)).mpr ⟨i, hne⟩)
    apply mem_interior_iff_mem_nhds.mpr
    filter_upwards [hB, hS] with y hyB hyS
    change y ∉ O
    intro hyO
    have hyO' : φ.symm (φ y) ∈ O := by rw [φ.left_inv hyS]; exact hyO
    obtain ⟨i, hi⟩ := (hpres (φ y) (hballU hyB)).mp hyO'
    exact hi (hzero i hyB)
  have hempty : interior A = ∅ := by
    rcases isClopen_iff.mp (show IsClopen (interior A) from ⟨hclosed, isOpen_interior⟩) with h | h
    · exact h
    · obtain ⟨x, hx⟩ := hO
      have hxA : x ∈ A := interior_subset (h.symm ▸ mem_univ x)
      exact False.elim (hxA hx)
  have hd := interior_eq_empty_iff_dense_compl.mp hempty
  simpa only [A, compl_compl] using hd

end Manifold
