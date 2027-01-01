/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Parabolic.InitialMassContinuity
import RicciFlow.Analysis.Integration.Measure.MonotoneTests

/-! # Joint initial continuity of the actual mass from a fixed compact-data test -/

open Set Filter MeasureTheory
open scoped Topology
namespace RicciFlow.Analysis.Parabolic
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- The actual nonnegative kernel mass, defined as one on the initial slice, is
jointly continuous there when one actual unit-interval test equals one near the
point and satisfies its affine compact-data estimate. No uncontrolled mass
integral is differentiated, and no kernel value on the diagonal is required. -/
theorem kernel_mass_continuousWithinAt_initial_of_test
    (μ : Measure X) (K : ℝ → X → X → ℝ) {a b A : ℝ} (hab : a ≤ b)
    (hK : ∀ t ∈ Ioc a b, ∀ x, Integrable (K t x) μ)
    (hK0 : ∀ t ∈ Ioc a b, ∀ x, ∀ᵐ y ∂μ, 0 ≤ K t x y)
    (hmass : ∀ t ∈ Ioc a b, ∀ x, (∫ y, K t x y ∂μ) ≤ 1)
    (f : X → ℝ) (hf : AEStronglyMeasurable f μ)
    (hbound : ∀ y, f y ∈ Icc 0 1) {x : X} (hone : f =ᶠ[𝓝 x] fun _ => 1)
    (hbarrier : ∀ t ∈ Ioc a b, ∀ z,
      |(∫ y, K t z y * f y ∂μ) - f z| ≤ A * (t - a)) :
    ContinuousWithinAt
      (fun z : ℝ × X => if z.1 = a then 1 else ∫ y, K z.1 z.2 y ∂μ)
      (Icc a b ×ˢ univ) (a, x) := by
  classical
  let m : ℝ → X → ℝ := fun t z => if t = a then 1 else ∫ y, K t z y ∂μ
  apply (continuousWithinAt_initial_of_test_barrier (A := A) m hab f hone ?_ ?_).2
  · intro t ht z
    by_cases hta : t = a
    · simp [m, hta]
    · exact (ite_eq_right hta).trans_le (hmass t ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩ z)
  · intro t ht z
    by_cases hta : t = a
    · simpa [m, hta] using (hbound z).2
    · have ht' : t ∈ Ioc a b := ⟨lt_of_le_of_ne ht.1 (Ne.symm hta), ht.2⟩
      have hi := RicciFlow.Analysis.Integration.Measure.integrable_density_mul_unit_test
        (hK t ht' z) hf (Eventually.of_forall hbound)
      have hle : (∫ y, K t z y * f y ∂μ) ≤ ∫ y, K t z y ∂μ := by
        apply integral_mono_ae hi (hK t ht' z)
        filter_upwards [hK0 t ht' z] with y hy
        exact mul_le_of_le_one_right hy (hbound y).2
      have hb := (abs_le.mp (hbarrier t ht' z)).1
      dsimp only [m]
      rw [ite_eq_right hta]
      linarith
end RicciFlow.Analysis.Parabolic
