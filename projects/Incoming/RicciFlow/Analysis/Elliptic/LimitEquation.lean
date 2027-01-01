/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.CarrierLimit
import RicciFlow.Analysis.Elliptic.LimitVolume
import RicciFlow.Analysis.Elliptic.StokesStep
import RicciFlow.Analysis.Elliptic.ConcaveResolvent

/-! # The singular equation from regular limit data

The data on the compactification and the pointwise equations on the
regular locus have different roles. In particular the approximating
matrices may belong to different background classes.
-/

open Filter Real Set
open scoped Topology ContDiff ComplexOrder

namespace MeasureTheory.RegularMassChart

variable {X Y I : Type*} [TopologicalSpace X] [MeasurableSpace X]
  [TopologicalSpace Y] [MeasurableSpace Y] {d : ℕ} {C : RegularMassChart X Y d}
  {D : I → LeviMean Y} {τ μ : Measure X} {v u : X → ℝ} {h : ℝ}

/-- Data on the regular locus after selecting a convergent subsequence.
The functions Vⱼ need only be continuous on the compact carriers where
they are used. A continuous extension of the limit is a separate input.
The old input is allowed to vary in the smooth approximations. -/
def HasResolutionLimit (C : RegularMassChart X Y d) (D : I → LeviMean Y)
    (τ μ : Measure X) (h : ℝ) (v u : X → ℝ) : Prop :=
  ∃ (f : Y → ℝ) (V : ℕ → Y → ℝ) (F : X → ℝ),
    Continuous f ∧ u = f ∘ C.inclusion ∧
    (∀ x, ContDiffAt ℝ ∞ (u ∘ C.chart x) 0) ∧
    HasLocalMeanLimits D (range C.inclusion) V f ∧
    Measurable F ∧ μ = τ.withDensity (fun x => ENNReal.ofReal (exp (F x))) ∧
    ∀ x, ∃ (G : ℕ → Matrix (Fin d) (Fin d) ℂ) (a b : ℕ → ℝ),
      Tendsto G atTop (𝓝 (C.spatialMatrix u x)) ∧
      Tendsto (fun j => V j (C.inclusion x)) atTop (𝓝 (u x)) ∧
      Tendsto a atTop (𝓝 (v x)) ∧ Tendsto b atTop (𝓝 (F x)) ∧
      ∀ᶠ j in atTop, (G j).PosSemidef ∧
        (G j).topCoefficient = exp (b j + (V j (C.inclusion x) - a j) / (2 * h))

variable [T2Space Y] [OpensMeasurableSpace Y]

omit [TopologicalSpace X] in
/-- The regular limit is positive definite and has the correct density
at each point. Neither conclusion requires convergence of derivatives
across the deleted set. -/
theorem HasResolutionLimit.regular (lim : C.HasResolutionLimit D τ μ h v u) :
    u ∈ C.regularOutputs D ∧
    ∃ F : X → ℝ, Measurable F ∧ μ = τ.withDensity (fun x => ENNReal.ofReal (exp (F x))) ∧
      ∀ x, (C.spatialMatrix u x).topCoefficient = exp (F x + (u x - v x) / (2 * h)) := by
  obtain ⟨f, V, F, cf, rep, smooth, tests, mf, vol, data⟩ := lim
  have pass (x : X) : (C.spatialMatrix u x).PosDef ∧
      (C.spatialMatrix u x).topCoefficient = exp (F x + (u x - v x) / (2 * h)) := by
    obtain ⟨G, a, b, metric, value, old, ref, eq⟩ := data x
    exact Matrix.posDef_of_volume_limit metric (eq.mono fun _ h => h.1)
      (ref.add ((value.sub old).div_const (2 * h))) (eq.mono fun _ h => h.2)
  exact ⟨⟨smooth, fun x => (pass x).1, f, cf, rep, tests.strict cf⟩,
    F, mf, vol, fun x => (pass x).2⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}

/-- Only the smooth volume law for the limiting function is used.
The mass operator lives on X, the regular locus. -/
theorem HasResolutionLimit.solve [OpensMeasurableSpace X]
    (lim : C.HasResolutionLimit D τ μ h v u) (model : C.HasStokesModel E D τ P m)
    (mv : Measurable v) : SolvesExponentialStep P m μ h v u := by
  obtain ⟨⟨sm, _, f, cf, rfl, sf⟩, F, mf, ref, eq⟩ := lim.regular
  obtain ⟨mem, _, _, law⟩ := model.volume f cf sf sm
  have mu := (cf.comp model.inducing.continuous).measurable
  refine ⟨mem, ?_⟩
  have meas : Measurable (fun x => ((f ∘ C.inclusion) x - v x) / (2 * h)) :=
    (mu.sub mv).div_const _
  rw [law, exponentialStep, ref, exp_density_add τ mf meas]
  congr 1
  funext x
  rw [eq]

end MeasureTheory.RegularMassChart
