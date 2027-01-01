/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.MeanClosure
import RicciFlow.Analysis.Elliptic.StrictMeans

/-! # Passing mean inequalities on one compact carrier at a time

The smoothing lives on a resolution. We only need uniform convergence
on the compact carrier of each regular test. There is no global
uniform convergence assumption across the exceptional set.
-/

open Filter Set MeasureTheory
open scoped Topology

namespace Real

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
  [OpensMeasurableSpace Y] {I : Type*} {D : I → LeviMean Y}
  {d : LeviMean Y} {c : ℝ} {f : Y → ℝ} {v : ℕ → Y → ℝ}

/-- Allow an error from the varying background that tends to zero
on each individual test. -/
theorem LeviMean.Tests.of_carrier_limit (cf : ContinuousOn f d.carrier)
    (lim : TendstoUniformlyOn v f atTop d.carrier)
    (test : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ContinuousOn (v j) d.carrier ∧
      v j d.center + c * d.scale ≤ (∫ y, v j y ∂d.μ) + d.background + ε) :
    d.Tests c f := by
  let _ := d.prob
  have ci := d.integrable cf
  unfold LeviMean.Tests
  by_contra! gap
  let δ := (f d.center + c * d.scale - ((∫ y, f y ∂d.μ) + d.background)) / 4
  have hd : 0 < δ := by unfold δ; linarith
  obtain ⟨j, hj, cv, old⟩ :=
    ((Metric.tendstoUniformlyOn_iff.mp lim δ hd).and (test δ hd)).exists
  have estimate : (∫ y, v j y ∂d.μ) ≤ ∫ y, f y + δ ∂d.μ := by
    refine integral_mono_ae (d.integrable cv) (ci.add (integrable_const δ)) ?_
    filter_upwards [d.supported] with y hy
    have near := hj y hy
    rw [Real.dist_eq] at near
    change v j y ≤ f y + δ
    linarith [(abs_lt.mp near).1]
  rw [integral_add ci (integrable_const δ), integral_const, probReal_univ, one_smul] at estimate
  have near := hj d.center d.mem
  rw [Real.dist_eq] at near
  unfold δ at estimate near old
  linarith [(abs_lt.mp near).2]

/-- One margin and one neighborhood for each regular point. The
index at which an approximation is good may depend on the disk. -/
def HasLocalMeanLimits (D : I → LeviMean Y) (s : Set Y)
    (v : ℕ → Y → ℝ) (f : Y → ℝ) : Prop :=
  ∀ y ∈ s, ∃ c : ℝ, 0 < c ∧ ∃ U ∈ 𝓝 y, U ⊆ s ∧
    ∀ i, (D i).carrier ⊆ U → TendstoUniformlyOn v f atTop (D i).carrier ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, ContinuousOn (v j) (D i).carrier ∧
        v j (D i).center + c * (D i).scale ≤
          (∫ x, v j x ∂(D i).μ) + (D i).background + ε

/-- All these margins pass to the limit without halving them. -/
theorem HasLocalMeanLimits.strict {s : Set Y} (h : HasLocalMeanLimits D s v f)
    (cf : Continuous f) (y : Y) (hy : y ∈ s) : HasStrictMeans D y f := by
  obtain ⟨a, ha, U, hu, _, tests⟩ := h y hy
  refine ⟨a, ha, U, hu, cf.continuousOn, fun i hi => ?_⟩
  exact LeviMean.Tests.of_carrier_limit cf.continuousOn (tests i hi).1 (tests i hi).2

end Real
