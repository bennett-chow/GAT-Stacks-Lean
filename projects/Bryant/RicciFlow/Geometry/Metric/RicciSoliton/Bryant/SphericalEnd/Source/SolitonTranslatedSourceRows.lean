/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SolitonTranslatedLimitPoint

/-! # A tracked central label supplies the distinguished mass for distant translated rows -/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Bamler.MetricFlow
open scoped Topology ENNReal NNReal
universe u v
namespace BryantBlueprint.SteadyTranslation
variable {I : Option ℕ → Set ℝ} {F : ∀ o, MetricFlow.{u} (I o)} {J : Set ℝ}
  (C : Correspondence.{u, v} F J) (μ : ∀ o, (F o).ConjugateHeatFlow)

/-- A controlled later pole at bounded distance from a convergent central label
is visible to the distinguished heat flow. The distance bound may depend on the
translated label and test radius, and the later pole need not already have a limit. -/
theorem translatedRowBounds_of_central_label {s : ℝ} (hs : ∀ o, s ∈ C.times o)
    (z : ∀ n, (F (some n)).Slice (retainedSliceTime C hs (some n)))
    (hrow : ∀ r : ℝ, 0 < r → r ≤ 1 → ∃ t : ℝ, ∃ ht : ∀ o, t ∈ C.times o, ∃ hst : s < t,
      C.StrictlyConvergesWithin ht (fun o => (μ o).probability (retainedSliceTime C ht o)) ∧
      ((μ none).probability (retainedSliceTime C ht none)).toMeasure.support = univ ∧
      ∃ (b : ∀ o, (F o).Slice (retainedSliceTime C ht o))
        (x : ∀ n, (F (some n)).Slice (retainedSliceTime C ht (some n))) (D : ℝ),
        Tendsto (fun n => C.embedding (some n) ⟨t,ht _⟩ (b (some n))) atTop
          (𝓝 (C.embedding none ⟨t,ht none⟩ (b none))) ∧
        (∀ᶠ n in atTop, dist (x n) (b (some n)) ≤ D) ∧
        ∀ᶠ n in atTop, 1 / 2 ≤ ((F (some n)).kernel (retainedSliceTime C hs (some n))
          (retainedSliceTime C ht (some n)) hst.le (x n)).real (Metric.ball (z n) r)) :
    TranslatedRowBounds C μ hs z := by
  intro r hr hr₁
  obtain ⟨t,ht,hst,hμ,hfull,b,x,D,hb,hd,hrow⟩ := hrow r hr hr₁
  obtain ⟨m,hm,hV⟩ := C.eventually_le_measure_ball_of_dist_le ht
    (fun o => (μ o).probability (retainedSliceTime C ht o)) hμ hfull b hb x hd
  have hD : 0 ≤ D := hd.exists.elim fun n hn => dist_nonneg.trans hn
  refine ⟨t,ht,hst,x,fun n => Metric.ball (x n) (D+2),D+2,m,by linarith,hm,?_⟩
  filter_upwards [hV,hrow] with n hn hrow
  exact ⟨Metric.isOpen_ball.measurableSet,hn,fun y hy =>
    (dist_comm (x n) y).le.trans (Metric.mem_ball.mp hy).le,hrow⟩

end BryantBlueprint.SteadyTranslation
