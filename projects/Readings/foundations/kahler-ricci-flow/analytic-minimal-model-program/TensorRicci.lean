/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionLogLaw
import RicciFlow.Analysis.Elliptic.StationaryMetric

/-! # The contracted curvature identity on the resolution -/

open Filter InnerProductSpace Laplacian Real
open scoped ContDiff Topology

namespace Matrix.IsNormalPotential

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n d : ℕ}
  {G H : E → Matrix (Fin n) (Fin n) ℂ} {F : E → ℝ} {u v : Fin n → E}

/-- The coordinate disk is unit for the solved metric at its center. -/
theorem lap_axis (g : IsNormalPotential G F u v) (i : Fin n) :
    Δ (F ∘ axisMap (u i) (v i)) 0 = 1 := by
  have cf : ContDiffAt ℝ 2 (F ∘ axisMap (u i) (v i)) 0 :=
    (g.potential.comp (axisMap_contDiff _ _)).contDiffAt.of_le (by simp)
  rw [← axisSum_of_disk (f := F) (g := F ∘ axisMap (u i) (v i))
    (u := u i) (v := v i) (Eventually.of_forall fun _ => rfl) cf,
    axisSum_smooth g.potential, ← g.diagonal]
  simp [g.center]

/-- Split off the second derivative of the inverse reference metric.
The other trace is exactly the log determinant derivative. -/
theorem tensor_trace (g : IsNormalPotential G F u v) (H : E → Matrix (Fin n) (Fin n) ℂ)
    (i : Fin n) :
    (∑ k, -(tensorSecond G H (u k) i + tensorSecond G H (v k) i)) =
      -axisSum (u i) (v i) (fun z => log (G z).det.re) -
        ∑ k, axisSum (u k) (v k) (fun z => (H z i i).re) := by
  rw [← g.trace_diagonal, sub_eq_add_neg, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tensorSecond axisSum
  ring

/-- The determinant equation accounts for all signs and both factors
of four. The inverse reference metric contributes b. -/
theorem curvature (g : IsNormalPotential G F u v) (i : Fin n)
    {R : ℂ → ℝ} {L : ℝ} {a : Fin d → ℝ} {s : Fin d → ℂ → ℝ}
    (hr : ContDiffAt ℝ 2 R 0) (hs : ∀ l, ContDiffAt ℝ 2 (s l) 0)
    (eq : ∀ᶠ z in 𝓝 (0 : ℂ), log (G (axisMap (u i) (v i) z)).det.re =
      4 * L * F (axisMap (u i) (v i) z) + R z + ∑ l, a l * s l z)
    (H : E → Matrix (Fin n) (Fin n) ℂ) :
    (∑ k, -(tensorSecond G H (u k) i + tensorSecond G H (v k) i)) =
      4 * (-L + -Δ R 0 / 4 - ∑ l, a l * (Δ (s l) 0 / 4) -
        ∑ k, axisSum (u k) (v k) (fun z => (H z i i).re) / 4) := by
  have cf : ContDiffAt ℝ 2 (F ∘ axisMap (u i) (v i)) 0 :=
    (g.potential.comp (axisMap_contDiff _ _)).contDiffAt.of_le (by simp)
  rw [g.tensor_trace, axisSum_log_law (f := fun z => log (G z).det.re)
    (u := u i) (v := v i) cf (g.lap_axis i) hr hs eq, ← Finset.sum_div]
  ring

end Matrix.IsNormalPotential
