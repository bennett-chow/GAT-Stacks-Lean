/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Algebra
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative

/-! # Smooth convergence of normalized inverse chart averages

On an overlap each local inverse has the same limiting value wherever its
weight is nonzero. Normalizing the finite sum preserves that common limit
and all its derivatives in the reference chart.
-/

noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Local inverse maps may have different smooth extensions across the zero
sets of their weights. Uniform convergence of their jets and of the weights
gives smooth convergence of their normalized average on each compact subset. -/
theorem closedRegularSlice_normalized_inverse_average_jets
    {E F ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [Fintype ι]
    {U : Set E} (hU : IsOpen U) (a : ι → ℕ → E → ℝ) (b : ι → E → ℝ)
    (u : ι → ℕ → E → F) (v : ι → E → F) (f : E → F)
    (weight : ∀ j, MapCInfConvergenceOnCompacts U (a j) (b j))
    (chart : ∀ j, MapCInfConvergenceOnCompacts U (u j) (v j))
    (sa : ∀ j k, ContDiffOn ℝ ∞ (a j k) U) (sb : ∀ j, ContDiffOn ℝ ∞ (b j) U)
    (su : ∀ j k, ContDiffOn ℝ ∞ (u j k) U) (sv : ∀ j, ContDiffOn ℝ ∞ (v j) U)
    (rowPos : ∀ k, ∀ x ∈ U, 0 < ∑ j, a j k x) (pos : ∀ x ∈ U, 0 < ∑ j, b j x)
    (agree : ∀ j, ∀ x ∈ U, b j x ≠ 0 → v j x = f x) :
    MapCInfConvergenceOnCompacts U
      (fun k x => (∑ j, a j k x)⁻¹ • ∑ j, a j k x • u j k x) f := by
  classical
  let T := (ι → ℝ) × (ι → F)
  let den (p : T) := ∑ j, p.1 j
  let num (p : T) := ∑ j, p.1 j • p.2 j
  let V := {p : T | 0 < den p}
  have sd : ContDiff ℝ ∞ den := by
    change ContDiff ℝ ∞ (fun p : (ι → ℝ) × (ι → F) => ∑ j, p.1 j)
    exact ContDiff.sum fun j _ => (contDiff_apply ℝ ℝ j).comp contDiff_fst
  have sn : ContDiff ℝ ∞ num := by
    change ContDiff ℝ ∞ (fun p : (ι → ℝ) × (ι → F) => ∑ j, p.1 j • p.2 j)
    exact ContDiff.sum fun j _ => ((contDiff_apply ℝ ℝ j).comp contDiff_fst).smul
      ((contDiff_apply ℝ F j).comp contDiff_snd)
  have hV : IsOpen V := isOpen_lt continuous_const sd.continuous
  have smooth : ContDiffOn ℝ ∞ (fun p : T => (den p)⁻¹ • num p) V :=
    (sd.contDiffOn.inv fun _ h => ne_of_gt h).smul sn.contDiffOn
  have ha := mapCInfConvergence_pi hU weight sa sb
  have hu := mapCInfConvergence_pi hU chart su sv
  have pair := mapCInfConvergence_prodMk hU ha hu (fun k => contDiffOn_pi.mpr fun j => sa j k)
    (contDiffOn_pi.mpr sb) (fun k => contDiffOn_pi.mpr fun j => su j k) (contDiffOn_pi.mpr sv)
  have limit := MapCInfConvergenceOnCompacts.comp_of_finiteDimensional hU hV pair
    (mapCInfConvergence_const (U := V) (fun p : T => (den p)⁻¹ • num p))
    (fun k => (contDiffOn_pi.mpr fun j => sa j k).prodMk (contDiffOn_pi.mpr fun j => su j k))
    ((contDiffOn_pi.mpr sb).prodMk (contDiffOn_pi.mpr sv))
    (fun _ => smooth) smooth (fun x hx => pos x hx) (fun k x hx => rowPos k x hx)
  apply limit.congr hU (fun _ _ _ => rfl)
  intro x hx
  change f x = (∑ j, b j x)⁻¹ • ∑ j, b j x • v j x
  have eq : ∑ j, b j x • v j x = (∑ j, b j x) • f x := by
    rw [Finset.sum_smul]
    apply Finset.sum_congr rfl
    intro j _
    by_cases zero : b j x = 0
    · simp [zero]
    · rw [agree j x hx zero]
  rw [eq, inv_smul_smul₀ (pos x hx).ne']

end RicciFlow.VolumeDichotomy
