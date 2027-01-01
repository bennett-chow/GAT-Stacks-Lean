/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ResolutionReference
import RicciFlow.Analysis.Elliptic.ChartProductLaw

/-! # Lift the prescribed reference instead of solving a new reference problem -/

open AddCircle Real Set
open scoped ContDiff

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X]
  {P : ℕ → Set (X → ℝ)} {m : ℕ → (X → ℝ) → Measure X} {ν : ℕ → Measure X}
  {W R : ℝ}

/-- The vertical potential is zero. The normalization of the top
power cancels the vertical coefficient, including when it varies
with the approximation. -/
theorem HasBoundedReference.flat {Y : Type*} [TopologicalSpace Y] {p : ℝ} {n : ℕ}
    {Q : ℕ → Set (X × AddCircle p × AddCircle p → ℝ)}
    {q : ℕ → (X × AddCircle p × AddCircle p → ℝ) → Measure (X × AddCircle p × AddCircle p)}
    {ρ : Measure (AddCircle p × AddCircle p)} [SFinite ρ]
    {C : ℕ → RegularMassChart X Y n} {τ : ℕ → Measure X} {M : ℕ → ℝ}
    (data : HasBoundedReference P m ν W R)
    (spatial : ∀ j, ∀ w ∈ P j, (C j).HasSpatialVolume (τ j) w (m j w))
    (product : ∀ j, (C j).HasProductVolumes (τ j) ρ (M j) (Q j) (q j))
    (scale : ∀ j, 0 < M j) :
    HasBoundedReference Q q (fun j => (ν j).prod ρ) W R := by
  intro j
  obtain ⟨w, c, hw, mass, hc, logc, bound⟩ := data j
  have flat : (0 : AddCircle p × AddCircle p → ℝ) ∈ flatPositive p (M j) := by
    refine ⟨contDiff_const, fun z => ?_⟩
    simpa [flatLevi] using scale j
  obtain ⟨mem, law⟩ := (product j).separated (spatial j w hw) (scale j) flat
  have unit : normalizedFlatVolume ρ (M j) 0 = ρ := by
    simp [normalizedFlatVolume, flatLevi, withDensity_const]
  simp only [Pi.zero_apply, add_zero, unit] at mem law
  refine ⟨_, c, mem, ?_, hc, logc, fun x => bound x.1⟩
  rw [law, mass, prod_withDensity_left measurable_const]

variable [TopologicalSpace X] [OpensMeasurableSpace X] [∀ j, (ν j).IsOpenPosMeasure]
  {Q : ℕ → Set (X → ℝ)} {u v : ℕ → X → ℝ} {h L : ℝ}

/-- The comparison class Q may be larger than the smooth reference
class P. The input v is arbitrary, including a mixed product input. -/
theorem HasBoundedReference.estimate (data : HasBoundedReference P m ν W R)
    (sub : ∀ j, P j ⊆ Q j) (localMass : ∀ j, IsLocalFixedMass (Q j) (m j))
    (hh : 0 < h) (mv : ∀ j, Measurable (v j)) (bound : ∀ j x, |v j x| ≤ L)
    (sol : ∀ j, SolvesExponentialStep (Q j) (m j) (ν j) h (v j) (u j)) :
    ∀ j x, |u j x| ≤ L + W + 2 * h * R := by
  intro j x
  obtain ⟨w, c, hw, mass, hc, logc, wb⟩ := data j
  have centered := (sol j).prescribed_center (localMass j) (sub j hw) mass hh hc
    (mv j) (bound j) wb x
  calc
    _ = |u j x - 2 * h * log c + 2 * h * log c| := by rw [sub_add_cancel]
    _ ≤ _ := by
      refine (abs_add_le _ _).trans (add_le_add centered ?_)
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * h)]
      exact mul_le_mul_of_nonneg_left logc (by positivity)

end MeasureTheory
