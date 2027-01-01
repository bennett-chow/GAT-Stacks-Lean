/-
Copyright (c) 2026 Bennett Chow and Peng Lu. All rights reserved.
No license is granted by this file.
Codex-assisted consolidation of the Chow–Lu outgoing comparison.
-/
import StepMass
import RicciFlow.Analysis.Elliptic.ShortRecovery

/-! # A lower barrier using the first elliptic step alone

Use the same old datum as in the central grid and take one step all
the way to T. The interpolation with that output provides a lower
mass bound at every earlier time. There is no upper comparison class.
-/

open Set Real MeasureTheory
open scoped ENNReal

namespace MMPCheck

/-- The comparison density of the step to T is the exponential of
half the slope of the interpolating line. -/
theorem central_lower_from_first
    {G : Type*} [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G]
    {P : ℝ → Set (G → ℝ)} {m : ℝ → (G → ℝ) → Measure G} {μ : Measure G}
    {n : ℕ} {g w : G → ℝ} {T M : ℝ} (ht : 0 < T)
    (fixed : IsLocalFixedMass (P T) (m T)) (bdd : IsBoundedClass (P T))
    (hg : Measurable g) (bound : ∀ x, |g x| ≤ M)
    (step : SolvesExponentialStep (P T) (m T) μ T g w)
    (lower : ∀ s ∈ Ioc 0 T,
      let v := fun x => (1 - s / T) * g x + s / T * w x
      v ∈ P s ∧ ENNReal.ofReal ((s / T) ^ n) • m T w ≤ m s v) :
    ∃ (A : G → ℝ) (a B C : ℝ), 0 < a ∧ Measurable A ∧
      (∀ x, -B ≤ A x ∧ A x ≤ C + 2 * log a) ∧
      ∀ s ∈ Ioc 0 T, (fun x => g x + s * A x) ∈ P s ∧
        μ.withDensity (fun _ => ENNReal.ofReal (a * s ^ n)) ≤ m s (fun x => g x + s * A x) := by
  obtain ⟨K, _, wk⟩ := bdd _ step.1
  let A := fun x => (w x - g x) / T
  let B := (K + M) / T
  let a := exp (-B / 2) / T ^ n
  have ab (x : G) : |A x| ≤ B := by
    unfold A B
    rw [abs_div, abs_of_pos ht]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add (wk x) (bound x))) ht.le
  have law : μ.withDensity (fun _ => ENNReal.ofReal (exp (-B / 2))) ≤ m T w := by
    rw [step.2, exponentialStep]
    apply withDensity_mono
    refine ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (exp_le_exp.mpr ?_)
    rw [show (w x - g x) / (2 * T) = A x / 2 by unfold A; ring]
    exact div_le_div_of_nonneg_right (abs_le.mp (ab x)).1 (by norm_num)
  refine ⟨A, a, B, B - 2 * log a, by unfold a; positivity,
    ((fixed.continuous _ step.1).measurable.sub hg).div_const T, ?_, ?_⟩
  · intro x
    rw [sub_add_cancel]
    exact abs_le.mp (ab x)
  intro s hs
  have aff : (fun x => g x + s * A x) = fun x => (1 - s / T) * g x + s / T * w x := by
    funext x
    unfold A
    ring
  rw [aff]
  exact ⟨(lower s hs).1, (lower_mass_factor ht hs.1 n law).trans (lower s hs).2⟩

end MMPCheck
