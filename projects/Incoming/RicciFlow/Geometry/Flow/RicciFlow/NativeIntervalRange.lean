/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Schauder.Elliptic.ConstantCoefficient.Estimate
import RicciFlow.Geometry.Flow.RicciFlow.NativeQuotientSource

/-! # Length of the covered scalar range -/
noncomputable section
open scoped Matrix.Norms.Elementwise Topology ENNReal NNReal ContDiff
open Filter Set MeasureTheory
namespace DifferentialGeometry.PDE.RicciFlow

/-- A continuous scalar on a connected space whose image is
covered by finitely many intervals has oscillation at most the
sum of their lengths. The centers may depend on the scalar. -/
def nativeIntervalRangeContract : Prop :=
  ∀ (X : Type*) [TopologicalSpace X] [PreconnectedSpace X] {N : ℕ}
    (c a : Fin N → ℝ) (f : X → ℝ), Continuous f → (∀ i, 0 ≤ a i) →
    (∀ x, ∃ i, |f x - c i| ≤ a i) → ∀ x y, f x - f y ≤ ∑ i, 2 * a i

/-- Compare interval lengths after using the intermediate
value theorem. The intervals can overlap freely. -/
theorem native_interval_range : nativeIntervalRangeContract := by
  intro X _ _ N c a f hf ha hc x y
  let I := fun i => Icc (c i - a i) (c i + a i)
  have hs : Icc (f y) (f x) ⊆ ⋃ i, I i := by
    refine (intermediate_value_univ y x hf).trans ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨i, hi⟩ := hc z
    obtain ⟨h₁, h₂⟩ := abs_le.mp hi
    exact mem_iUnion.mpr ⟨i, by unfold I; exact ⟨by linarith, by linarith⟩⟩
  have hk : IsCompact (⋃ i, I i) := isCompact_iUnion fun _ => isCompact_Icc
  have he (i) : volume.real (I i) = 2 * a i := by
    unfold I
    rw [Real.volume_real_Icc_of_le (by linarith [ha i])]
    ring
  calc
    _ ≤ volume.real (Icc (f y) (f x)) := by rw [Real.volume_real_Icc]; exact le_max_left _ _
    _ ≤ volume.real (⋃ i, I i) := measureReal_mono hs hk.measure_ne_top
    _ ≤ ∑ i, volume.real (I i) := measureReal_iUnion_fintype_le _
    _ = _ := Finset.sum_congr rfl fun i _ => he i

end DifferentialGeometry.PDE.RicciFlow
end
