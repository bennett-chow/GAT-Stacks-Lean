/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.KltAtlas

/-! # The two volumes on a common resolution

Once the common vanishing factors of the maximal minors have been
removed, their squared lengths have a strictly positive sum. Thus we
may interchange the volumes in the chart estimate. This uses no
positive lower bound for a single minor.
-/

open Filter

namespace MeasureTheory

variable {d N : ℕ} {a b : Fin d → ℝ} {u v : (Fin d → ℂ) → ℝ}

/-- Interchange the densities after absorbing the nonsingular factor
of the Jacobian into the coefficient of the first monomial. -/
theorem IsJacobianChart.swap (chart : IsJacobianChart u v a b) :
    IsJacobianChart v u b a := by
  obtain ⟨n, U, V, g, cu, cv, cg, pos, fac⟩ := chart
  refine ⟨1, fun z => V z * ∑ i, ‖g i z‖ ^ 2, U, fun _ _ => 1,
    cv.mul (continuousOn_finsetSum _ fun i _ => (cg i).norm.pow 2),
    cu, fun _ => continuousOn_const, ?_, ?_⟩
  · intro z hz
    obtain ⟨hu, hv, i, hi⟩ := pos z hz
    exact ⟨mul_pos hv (Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨i, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hi)⟩), hu, 0, one_ne_zero⟩
  filter_upwards [fac] with z hz
  exact ⟨hz.2, by simpa using hz.1⟩

variable {X : Type*} [MeasurableSpace X] {V : Measure X} {f J : X → ℝ}
  {φ : Fin N → (Fin d → ℂ) → X} {α β : Fin N → Fin d → ℝ}

/-- For the reverse comparison we need locally integrable Jacobian
exponents. Orders of holomorphic minors are nonnegative. -/
theorem HasKltCharts.swap (atlas : HasKltCharts V f J φ α β)
    (hb : ∀ k i, -1 < β k i) : HasKltCharts V J f φ β α :=
  ⟨atlas.ambient, atlas.adapted, atlas.maps, atlas.cover, hb, fun k => (atlas.charts k).swap⟩

/-- The discrepancy condition implies finite adapted mass. -/
theorem HasKltCharts.integrable (atlas : HasKltCharts V f J φ α β) :
    Integrable f V := by
  apply Integrable.mono_measure _ atlas.cover
  refine integrable_finsetSum_measure.mpr fun k _ => ?_
  apply (integrable_map_measure atlas.adapted.aestronglyMeasurable
    (atlas.maps k).aemeasurable).mpr
  obtain ⟨A, _, _, _, bounds⟩ := (atlas.charts k).bounds
  refine ((integrable_crossing_power (atlas.discrepancy k)).const_mul A).mono'
    (atlas.adapted.comp (atlas.maps k)).aestronglyMeasurable ?_
  filter_upwards [bounds] with z hz
  rw [Real.norm_of_nonneg hz.1.le]
  exact hz.2.1

end MeasureTheory
