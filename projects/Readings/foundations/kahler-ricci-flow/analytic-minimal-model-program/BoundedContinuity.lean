/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ExponentialMoment
import RicciFlow.Analysis.Elliptic.ExceptionalNull
import RicciFlow.Analysis.Elliptic.ChartDensityMix

/-! # The measure equation before continuity

The bounded potential has a measure on the compact space. Identify
its restriction by a regular calculation, extend the equation over a
null set and check the power hypothesis. Only then use the external
continuity implication.
-/

open Set Filter

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
  {M θ : Measure Y} {τ σ : Measure X} {ι : X → Y}
  {u v : Y → ℝ} {h : ℝ}

/-- Identify the whole measure using the regular coefficient. No
continuity of the candidate is used in this argument. -/
theorem exponentialStep_of_regular_coefficient {F a : X → ℝ} {U : Set Y}
    (mi : Measurable ι) (mu : Measurable u) (mv : Measurable v) (mf : Measurable F)
    (ref : σ = τ.withDensity (fun x => ENNReal.ofReal (Real.exp (F x))))
    (volume : M.restrict U = (τ.withDensity (fun x => ENNReal.ofReal (a x))).map ι)
    (null : ∀ᵐ y ∂M, y ∈ U)
    (coeff : ∀ x, a x = Real.exp (F x + (u (ι x) - v (ι x)) / (2 * h))) :
    M = exponentialStep (σ.map ι) h v u := by
  rw [Measure.restrict_eq_self_of_ae_mem null] at volume
  rw [volume, ← exponentialStep_map mi mv mu, exponentialStep, ref]
  have meas : Measurable (fun x => (u (ι x) - v (ι x)) / (2 * h)) :=
    ((mu.comp mi).sub (mv.comp mi)).div_const _
  simp only [Function.comp_apply]
  rw [exp_density_add τ mf meas]
  apply congrArg (fun g => (τ.withDensity g).map ι)
  funext x
  rw [coeff]

variable [TopologicalSpace Y]

/-- An abstract hypothesis for the role of Cho and Choi's continuity
theorem. P encodes bounded plurisubharmonic potentials in a fixed
Kähler background. The operator assigns their global top measures. -/
def HasPowerContinuity (P : Set (Y → ℝ)) (mass : (Y → ℝ) → Measure Y)
    (θ : Measure Y) : Prop :=
  ∀ f ∈ P, HasHigherDensity (mass f) θ → Continuous f

/-- Check the input to continuity at a single node after the
exponential equation has been extended. -/
theorem HasPowerContinuity.at_step {P : Set (Y → ℝ)} {mass : (Y → ℝ) → Measure Y}
    (cont : HasPowerContinuity P mass θ) (admissible : u ∈ P)
    {ν : Measure Y} (vol : HasHigherDensity ν θ) (eq : mass u = exponentialStep ν h v u)
    {K : ℝ} (hh : 0 < h) (mu : Measurable u) (mv : Measurable v)
    (bound : ∀ y, u y - v y ≤ K) : Continuous u := by
  apply cont u admissible
  rw [eq]
  exact vol.exponential hh mu mv bound

end MeasureTheory
