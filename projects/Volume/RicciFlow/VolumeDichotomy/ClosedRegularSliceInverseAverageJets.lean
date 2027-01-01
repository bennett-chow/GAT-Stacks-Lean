/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Derivative
import DifferentialGeometry.Analysis.Calculus.MapConvergence.Composition

/-! # All derivatives of a finite average of inverse comparison charts

In a reference chart the partition weights vary with the closed row.
Their derivatives enter through the same finite weighted sum as the
inverse charts. In the limit only weights on the common diagonal contribute.
-/
noncomputable section
open Set Filter DifferentialGeometry.CheegerGromovCompactness
open scoped ContDiff Topology BigOperators
namespace RicciFlow.VolumeDichotomy
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- Convergence of all jets of the inverse-chart average, including
row-dependent weights and limit branches agreeing only on their supports. -/
theorem closedRegularSlice_inverse_average_jets {ι : Type*} [Fintype ι] {U : Set E} (hU : IsOpen U)
    (w : ι → ℕ → E → ℝ) (a : ι → E → ℝ) (e : ι → ℕ → E → F) (b : ι → E → F) (f : E → F)
    (hw : ∀ j, MapCInfConvergenceOnCompacts U (w j) (a j))
    (he : ∀ j, MapCInfConvergenceOnCompacts U (e j) (b j))
    (wsm : ∀ j n, ContDiffOn ℝ ∞ (w j n) U) (asm : ∀ j, ContDiffOn ℝ ∞ (a j) U)
    (esm : ∀ j n, ContDiffOn ℝ ∞ (e j n) U) (bsm : ∀ j, ContDiffOn ℝ ∞ (b j) U)
    (weight : ∀ x ∈ U, ∑ j, a j x = 1)
    (agree : ∀ j x, x ∈ U → a j x ≠ 0 → b j x = f x) :
    MapCInfConvergenceOnCompacts U (fun n x => ∑ j, w j n x • e j n x) f := by
  classical
  let pair (j : ι) (n : ℕ) (x : E) := (w j n x, e j n x)
  let lim (j : ι) (x : E) := (a j x, b j x)
  let blend (v : ι → ℝ × F) := ∑ j, (v j).1 • (v j).2
  have smooth : ContDiff ℝ ∞ blend := by
    apply ContDiff.sum
    intro i _
    exact (contDiff_fst.comp (contDiff_apply ℝ (ℝ × F) i)).smul
      (contDiff_snd.comp (contDiff_apply ℝ (ℝ × F) i))
  have row (i n) : ContDiffOn ℝ ∞ (pair i n) U := (wsm i n).prodMk (esm i n)
  have target (i) : ContDiffOn ℝ ∞ (lim i) U := (asm i).prodMk (bsm i)
  have paired (i) : MapCInfConvergenceOnCompacts U (pair i) (lim i) :=
    mapCInfConvergence_prodMk hU (hw i) (he i) (wsm i) (asm i) (esm i) (bsm i)
  have joint := mapCInfConvergence_pi hU paired row target
  have result := joint.comp_of_finiteDimensional hU isOpen_univ
    (mapCInfConvergence_const (U := univ) blend) (fun n => contDiffOn_pi.mpr fun j => row j n)
    (contDiffOn_pi.mpr target) (fun _ => smooth.contDiffOn) smooth.contDiffOn
    (mapsTo_univ _ _) (fun _ => mapsTo_univ _ _)
  refine result.congr hU (fun _ _ _ => rfl) ?_
  intro x hx
  change f x = ∑ j, a j x • b j x
  calc
    f x = (∑ j, a j x) • f x := by rw [weight x hx, one_smul]
    _ = ∑ j, a j x • b j x := by
      rw [Finset.sum_smul]
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : a j x = 0
      · simp [h]
      · rw [agree j x hx h]

end RicciFlow.VolumeDichotomy
