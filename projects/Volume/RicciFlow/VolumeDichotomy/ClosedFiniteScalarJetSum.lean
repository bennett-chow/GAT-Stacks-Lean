/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Adding finitely many jets on an open chart -/
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped Topology ContDiff
namespace RicciFlow.VolumeDichotomy

/-- Smoothness on the chart domain suffices for finite sums, including sums of
zero-extended observations taken in coordinates that are only locally smooth. -/
theorem closedChart_finite_sum_of_local_scalar_jets
    {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype J]
    {U : Set E} (op : IsOpen U) (F : J → ℕ → E → ℝ) (f : J → E → ℝ)
    (sF : ∀ j i, ContDiffOn ℝ ∞ (F j i) U) (sf : ∀ j, ContDiffOn ℝ ∞ (f j) U)
    (jets : ∀ j, MapCInfConvergenceOnCompacts U (F j) (f j)) :
    MapCInfConvergenceOnCompacts U (fun i z => ∑ j, F j i z) (fun z => ∑ j, f j z) := by
  classical
  intro K compact inside p ε pos
  let δ := ε / (Fintype.card J + 1 : ℝ)
  have small : 0 < δ := div_pos pos (by positivity)
  have piece (j : J) : ∀ᶠ i in atTop, ∀ r ≤ p, ∀ z ∈ K,
      mapDerivNorm r (F j i) (f j) z ≤ δ := by
    obtain ⟨i,bound⟩ := jets j K compact inside p δ small
    exact eventually_atTop.mpr ⟨i,bound⟩
  apply eventually_atTop.mp
  filter_upwards [eventually_all.mpr piece] with i bound
  intro r hr z hz
  let diff (j : J) (y : E) := F j i y - f j y
  have sd (j : J) : ContDiffAt ℝ r (diff j) z :=
    (((sF j i).sub (sf j)).contDiffAt (op.mem_nhds (inside hz))).of_le (by exact_mod_cast le_top)
  have eq : (fun y => (∑ j, F j i y) - ∑ j, f j y) = fun y => ∑ j, diff j y := by
    funext y
    simp only [diff,Finset.sum_sub_distrib]
  change ‖iteratedFDeriv ℝ r (fun y => (∑ j, F j i y) - ∑ j, f j y) z‖ ≤ ε
  rw [eq,iteratedFDeriv_fun_sum_apply (fun j _ => sd j)]
  calc
    _ ≤ ∑ j, ‖iteratedFDeriv ℝ r (diff j) z‖ := norm_sum_le _ _
    _ ≤ ∑ _ : J, δ := Finset.sum_le_sum (fun j _ => bound j r hr z hz)
    _ ≤ (Fintype.card J + 1 : ℝ) * δ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      linarith
    _ = ε := by dsimp [δ]; field_simp

end RicciFlow.VolumeDichotomy
