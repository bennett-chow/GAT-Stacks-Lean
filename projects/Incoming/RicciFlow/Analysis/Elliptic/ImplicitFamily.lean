/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ImplicitSolution

/-! # Joint continuity from the implicit measure equation -/

open Set Filter Function Topology

namespace MeasureTheory.SolvesExponentialStep

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X} {μ : Measure X} [μ.IsOpenPosMeasure]
  {h L : ℝ} {v u : X → ℝ → ℝ}

/-- A common parameter modulus for inputs gives the same modulus for
solutions. In particular, continuity in space becomes joint continuity. -/
theorem continuous_family (hm : IsLocalFixedMass P m) (hh : 0 < h)
    (node : ∀ r, SolvesExponentialStep P m μ h (fun x => v x r) (fun x => u x r))
    (meas : ∀ r, Measurable (fun x => v x r))
    (lip : ∀ x r s, |v x r - v x s| ≤ L * |r - s|) :
    Continuous (uncurry u) ∧ ∀ x r s, |u x r - u x s| ≤ L * |r - s| := by
  have bound (x : X) (r s : ℝ) : |u x r - u x s| ≤ L * |r - s| :=
    (node r).abs_sub_le (node s) hm hh (meas r) (meas s)
      (Eventually.of_forall fun y => lip y r s) x
  refine ⟨continuous_iff_continuousAt.mpr ?_, bound⟩
  rintro ⟨x, r⟩
  apply tendsto_iff_dist_tendsto_zero.mpr
  have c : Continuous (fun p : X × ℝ => u p.1 r) :=
    (hm.continuous _ (node r).1).comp continuous_fst
  have limit : Tendsto (fun p : X × ℝ => L * |p.2 - r| + dist (u p.1 r) (u x r))
      (𝓝 (x, r)) (𝓝 0) := by
    have hc : Continuous (fun p : X × ℝ => L * |p.2 - r| + dist (u p.1 r) (u x r)) :=
      ((continuous_const (y := L)).mul (continuous_snd.sub (continuous_const (y := r))).abs).add
      (c.dist (continuous_const (y := u x r)))
    simpa using hc.tendsto (x, r)
  apply squeeze_zero (fun _ => dist_nonneg) _ limit
  rintro ⟨y, s⟩
  refine (dist_triangle _ (u y r) _).trans (add_le_add_left ?_ _)
  rw [Real.dist_eq]
  exact bound y s r

end MeasureTheory.SolvesExponentialStep
