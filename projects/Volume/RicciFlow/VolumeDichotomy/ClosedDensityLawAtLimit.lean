/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Continuity of bounded density profiles at a full-mass endpoint

All densities use the same underlying volume. Their common part with the
limiting density gives an integrable majorant. When the limiting density
carries the entire allowed mass, the residual mass tends to zero.
-/
noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace RicciFlow.VolumeDichotomy

/-- Bounded continuous profiles can be tested against the varying density
itself. The reference volume may be infinite, and the approximating total
masses may be strictly smaller than the limiting mass. -/
theorem closedKernel_density_profile_tendsto_at_full_mass
    {X : Type*} [MeasurableSpace X] (m : Measure X) (k : ℕ → X → ℝ) (v : X → ℝ)
    (hk : ∀ j, Integrable (k j) m) (hv : Integrable v m)
    (pk : ∀ j x, 0 ≤ k j x) (pv : ∀ x, 0 ≤ v x)
    (cap : ∀ j, (∫ x, k j x ∂m) ≤ ∫ x, v x ∂m)
    (cv : ∀ᵐ x ∂m, Tendsto (fun j => k j x) atTop (𝓝 (v x)))
    (G : ℝ → ℝ) (hG : Continuous G) {B : ℝ} (hB : 0 ≤ B) (bound : ∀ a, |G a| ≤ B) :
    Tendsto (fun j => ∫ x, k j x * G (k j x) ∂m) atTop (𝓝 (∫ x, v x * G (v x) ∂m)) := by
  let c (j : ℕ) (x : X) := min (k j x) (v x)
  have pos (j : ℕ) (x : X) : 0 ≤ c j x := le_min (pk j x) (pv x)
  have small (j : ℕ) (x : X) : c j x ≤ v x := min_le_right _ _
  have cInt (j : ℕ) : Integrable (c j) m := (hk j).inf hv
  have cLim : ∀ᵐ x ∂m, Tendsto (fun j => c j x) atTop (𝓝 (v x)) := cv.mono fun x hx => by
    simpa only [c, min_self] using hx.min (tendsto_const_nhds (x := v x))
  have cMass : Tendsto (fun j => ∫ x, c j x ∂m) atTop (𝓝 (∫ x, v x ∂m)) := by
    apply tendsto_integral_of_dominated_convergence v
      (fun j => (cInt j).aestronglyMeasurable) hv _ cLim
    exact fun j => .of_forall fun x => (Real.norm_of_nonneg (pos j x)).trans_le (small j x)
  have gm (j : ℕ) : AEStronglyMeasurable (fun x => G (k j x)) m :=
    hG.comp_aestronglyMeasurable (hk j).aestronglyMeasurable
  have gnorm (j : ℕ) (x : X) : ‖G (k j x)‖ ≤ B := bound _
  have cValue : Tendsto (fun j => ∫ x, c j x * G (k j x) ∂m) atTop
      (𝓝 (∫ x, v x * G (v x) ∂m)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => v x * B)
      (fun j => (cInt j).aestronglyMeasurable.mul (gm j)) (hv.mul_const B)
    · intro j
      exact .of_forall fun x => by
        change ‖c j x * G (k j x)‖ ≤ v x * B
        rw [norm_mul, Real.norm_of_nonneg (pos j x)]
        exact mul_le_mul (small j x) (gnorm j x) (norm_nonneg _) (pv x)
    · filter_upwards [cv, cLim] with x hx hc
      exact hc.mul (hG.continuousAt.tendsto.comp hx)
  let residual (j : ℕ) (x : X) := k j x - c j x
  have residualInt (j : ℕ) : Integrable (residual j) m := (hk j).sub (cInt j)
  have error (j : ℕ) : ‖∫ x, residual j x * G (k j x) ∂m‖ ≤
      ((∫ x, v x ∂m) - ∫ x, c j x ∂m) * B := by
    apply (norm_integral_le_integral_norm _).trans
    calc
      _ ≤ ∫ x, residual j x * B ∂m := by
        apply integral_mono ((residualInt j).mul_bdd (gm j) (.of_forall (gnorm j))).norm
          ((residualInt j).mul_const B)
        intro x
        have nn : 0 ≤ residual j x := sub_nonneg.mpr (min_le_left _ _)
        change ‖residual j x * G (k j x)‖ ≤ residual j x * B
        rw [norm_mul, Real.norm_of_nonneg nn]
        exact mul_le_mul_of_nonneg_left (gnorm j x) nn
      _ = ((∫ x, k j x ∂m) - ∫ x, c j x ∂m) * B := by
        rw [integral_mul_const, ← integral_sub (hk j) (cInt j)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_right (cap j) _) hB
  have van : Tendsto (fun j => ∫ x, residual j x * G (k j x) ∂m) atTop (𝓝 0) := by
    apply squeeze_zero_norm error
    simpa only [sub_self, zero_mul] using
      ((tendsto_const_nhds (x := ∫ x, v x ∂m)).sub cMass).mul_const B
  have both := cValue.add van
  rw [add_zero] at both
  apply both.congr
  intro j
  rw [← integral_add ((cInt j).mul_bdd (gm j) (.of_forall (gnorm j)))
    ((residualInt j).mul_bdd (gm j) (.of_forall (gnorm j)))]
  apply integral_congr_ae
  exact .of_forall fun x => by dsimp only [residual]; ring

end RicciFlow.VolumeDichotomy
