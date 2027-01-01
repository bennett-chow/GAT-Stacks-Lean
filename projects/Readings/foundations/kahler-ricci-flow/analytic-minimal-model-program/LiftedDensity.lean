/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.RegularTransfer
import RicciFlow.Analysis.Elliptic.SmoothedEquations

/-! # The implicit measure equation determines the smooth coefficient -/

open Filter Set Real

namespace MeasureTheory

variable {X W : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace W] [MeasurableSpace W] [OpensMeasurableSpace W]
  {κ : X → W} {τ : Measure X} {σ : Measure W} {d f : X → ℝ}
  {Q : Set (W → ℝ)} {m : (W → ℝ) → Measure W} {h : ℝ} {old u : W → ℝ}

/-- Transfer both sides along the regular embedding. The determinant
formula is a formula for the geometric measure of the solution. It
need not include a pointwise equation for that determinant. -/
theorem SolvesExponentialStep.regular_density [τ.IsOpenPosMeasure]
    (sol : SolvesExponentialStep Q m σ h old u) (fixed : IsLocalFixedMass Q m)
    (lift : MeasurableEmbedding κ) (ck : Continuous κ)
    (mo : Measurable old) (co : Continuous (old ∘ κ))
    (cd : Continuous d) (pd : ∀ x, 0 < d x) (cf : Continuous f) (pf : ∀ x, 0 < f x)
    (vol : σ = (τ.withDensity (fun x => ENNReal.ofReal (f x))).map κ)
    (det : m u = (τ.withDensity (fun x => ENNReal.ofReal (d x))).map κ) :
    ∀ x, d x = f x * exp ((u (κ x) - old (κ x)) / (2 * h)) := by
  have cu := fixed.continuous u sol.1
  have fin := fixed.finite u sol.1
  rw [det, Measure.map_apply lift.measurable MeasurableSet.univ, preimage_univ] at fin
  have eq := det.symm.trans sol.2
  rw [vol, ← exponentialStep_map lift.measurable mo cu.measurable] at eq
  have same := lift.map_injective eq
  let g := fun x => exp ((u (κ x) - old (κ x)) / (2 * h))
  have cg : Continuous g := continuous_exp.comp (((cu.comp ck).sub co).div_const (2 * h))
  have sw : τ.withDensity (fun x => ENNReal.ofReal (d x)) =
      τ.withDensity (fun x => ENNReal.ofReal (f x * g x)) := by
    rw [same, exponentialStep]
    change (τ.withDensity _).withDensity (fun x => ENNReal.ofReal (g x)) = _
    rw [← withDensity_mul τ cf.measurable.ennreal_ofReal
      cg.measurable.ennreal_ofReal]
    congr 1
    exact funext fun x => (ENNReal.ofReal_mul (pf x).le).symm
  exact fun x => congrFun (continuous_density_unique cd (cf.mul cg) pd
    (fun y => mul_pos (pf y) (exp_pos _)) fin sw) x

end MeasureTheory
