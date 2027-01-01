/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! # Smoothness on an open neighborhood of a normal projection

A continuous selection satisfying an implicit equation through the base point
agrees locally with the implicit function. When the equation is smooth on a
neighborhood, recentering its solution gives one open domain for all orders.
-/

noncomputable section
open Set Filter ContinuousLinearMap
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

private theorem smooth_selection_at (f : F × E → E) (q : F → E) (x : F)
    (smooth : ContDiffAt ℝ ∞ f (x, q x))
    (inv : (fderiv ℝ f (x, q x) ∘L .inr ℝ F E).IsInvertible)
    (cont : ContinuousAt q x) (eqn : ∀ᶠ z in 𝓝 x, f (z, q z) = f (x, q x)) :
    ContDiffAt ℝ ∞ q x := by
  have pos : (∞ : ℕ∞ω) ≠ 0 := by decide
  have unique := smooth.eventually_apply_eq_iff_implicitFunction pos inv
  apply (smooth.contDiffAt_implicitFunction pos inv).congr_of_eventuallyEq
  filter_upwards [(tendsto_id.prodMk_nhds cont.tendsto).eventually unique, eqn] with z hz he
  exact (hz.mp he).symm

/-- A selection continuous at the base point and solving the same equation
nearby is smooth on one open neighborhood if the partial derivative there
is invertible and the equation itself is smooth near the base pair. -/
theorem closedRegularSlice_implicit_selection_smooth_on_neighborhood
    (f : F × E → E) (q : F → E) (x : F)
    (smooth : ∀ᶠ w in 𝓝 (x, q x), ContDiffAt ℝ ∞ f w)
    (inv : (fderiv ℝ f (x, q x) ∘L .inr ℝ F E).IsInvertible)
    (cont : ContinuousAt q x) (eqn : ∀ᶠ z in 𝓝 x, f (z, q z) = f (x, q x)) :
    ∃ U : Set F, IsOpen U ∧ x ∈ U ∧ ContDiffOn ℝ ∞ q U := by
  have base := smooth.self_of_nhds
  have deriv := (base.fderiv_right (m := 0) (by simp)).continuousAt
  have partial' : ContinuousAt (fun w => fderiv ℝ f w ∘L .inr ℝ F E) (x, q x) :=
    deriv.clm_comp continuousAt_const
  have graph := tendsto_id.prodMk_nhds cont.tendsto
  have here := smooth_selection_at f q x base inv cont eqn
  have nearby := (here.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  have all : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ ∞ q z := by
    filter_upwards [graph.eventually smooth, graph.eventually
      (partial'.tendsto.eventually inv.eventually_nhds), nearby, eqn, eqn.eventually_nhds]
      with z hs hi hc e he
    exact smooth_selection_at f q z hs hi hc.continuousAt (he.mono fun y hy => hy.trans e.symm)
  obtain ⟨U, sub, hU, hx⟩ := eventually_nhds_iff.mp all
  exact ⟨U, hU, hx, fun z hz => (sub z hz).contDiffWithinAt⟩

end RicciFlow.VolumeDichotomy
