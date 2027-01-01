/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Algebra
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Spatial derivatives of the potential of a convergent positive density -/
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

/-- On a fixed slice the logarithmic normalization of the conjugate kernel is
constant in space. All its spatial derivatives converge on compact subsets
once the positive smooth densities converge there with their derivatives. -/
theorem closedKernelPotential_slice_coordinate_jets
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U : Set E} (hU : IsOpen U)
    {k : ℕ → E → ℝ} {v : E → ℝ} (hc : MapCInfConvergenceOnCompacts U k v)
    (hs : ∀ᶠ i in atTop, ContDiffOn ℝ ∞ (k i) U ∧ MapsTo (k i) U (Ioi 0))
    (hv : ContDiffOn ℝ ∞ v U) (hpos : MapsTo v U (Ioi 0)) (c : ℝ) :
    MapCInfConvergenceOnCompacts U (fun i y => -Real.log (k i y) - c)
      (fun y => -Real.log (v y) - c) := by
  let A (x : ℝ) := -Real.log x - c
  have hA : ContDiffOn ℝ ∞ A (Ioi 0) := fun x hx =>
    ((Real.contDiffAt_log.mpr (ne_of_gt hx)).neg.sub contDiffAt_const).contDiffWithinAt
  obtain ⟨N, hN⟩ := eventually_atTop.mp hs
  have hσ : StrictMono (fun i : ℕ => i + N) := fun _ _ h => Nat.add_lt_add_right h N
  have h := MapCInfConvergenceOnCompacts.comp hU isOpen_Ioi (hc.comp_subseq hσ)
    (mapCInfConvergence_const (U := Ioi 0) A) (fun i => (hN (i + N) (Nat.le_add_left N i)).1)
    hv (fun _ => hA) hA hpos (fun i => (hN (i + N) (Nat.le_add_left N i)).2)
  intro C hC hCU p ε hε
  obtain ⟨i₀, hi₀⟩ := h C hC hCU p ε hε
  refine ⟨i₀ + N, fun i hi j hj y hy => ?_⟩
  have H := hi₀ (i - N) (by omega) j hj y hy
  simpa only [Nat.sub_add_cancel (show N ≤ i by omega), A] using H

end RicciFlow.VolumeDichotomy
