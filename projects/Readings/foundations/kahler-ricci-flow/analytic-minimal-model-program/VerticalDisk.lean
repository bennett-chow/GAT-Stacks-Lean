/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.JointSubmean

/-! # A disk in the parameter direction alone

The spatial direction remains zero under every rotation, so we
only need the background in the zero direction. No potential for
the entire spatial background is required.
-/

open Real Set Filter
open scoped Topology ContDiff

namespace MeasureTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : Set E} {R : ℝ}
  {b : E → E → ℝ} {u : E → ℝ → ℝ} {A : E →L[ℝ] E}
  {x : E} {r d : ℝ}

/-- Submean inequality for the parameter profile. Only the
vanishing of the background on the zero vector at the fixed point
is needed. -/
theorem HasPositiveJointCurrent.vertical_mean (h : HasPositiveJointCurrent μ U R A b u)
    (ho : IsOpen U) (hx : x ∈ U) (hz : b x 0 = 0)
    (inside : ∀ z : ℂ, ‖z‖ ≤ 1 → r + d * z.re ∈ Ioo (-R) R)
    (ν : Measure Circle) [IsProbabilityMeasure ν] [ν.IsMulRightInvariant] :
    u x r ≤ ∫ i : Circle, u x (r + d * (i : ℂ).re) ∂ν := by
  let f := fun z : ℂ => u x (r + d * z.re)
  have cf : Continuous f := h.1.comp (continuous_const.prodMk
    (continuous_const.add (continuous_const.mul Complex.continuous_re)))
  have strict : Complex.HasStrictDiskApproximation f := by
    apply Complex.strictDiskApproximation_of_error
    intro i δ hd
    let p : E × ℝ × ℝ := (x, r, 0)
    let a := d * (i : ℂ).re
    let c := d * (i : ℂ).im
    have eq (z : ℂ) : (jointDisk A p 0 a c z).2.1 = r + d * ((i : ℂ) * z).re := by
      simp only [jointDisk, p, a, c, Complex.mul_re]
      ring
    have stay : ∀ z : ℂ, ‖z‖ ≤ 1 → jointDisk A p 0 a c z ∈
        U ×ˢ (Ioo (-R) R ×ˢ univ) := by
      intro z hnorm
      refine ⟨by simpa [jointDisk, p] using hx, ?_, mem_univ _⟩
      rw [eq]
      exact inside _ (by simpa using hnorm)
    obtain ⟨g, cg, near⟩ := h.disk_approximation (B := fun _ => 0) ho contDiff_const stay
      (fun z _ => by simp [leviTest, jointDisk, p, hz]) hd
    refine ⟨g, cg, fun z zn => ?_⟩
    have hg := near z zn
    simp only [diskPotential, eq, zero_add] at hg
    simpa [jointDisk, p, f] using hg
  simpa [f] using strict.submean (cf.comp continuous_subtype_val) ν

end MeasureTheory
