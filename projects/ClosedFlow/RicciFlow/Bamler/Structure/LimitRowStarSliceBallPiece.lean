/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.ParabolicTopology

/-! # Uniform same-time balls about a compact set in the natural topology

For a metric flow whose parabolic balls are all admissible (for instance on the time domain
`Iic 0`), a compact `K` inside an open `V` of the natural topology (Bamler journal
Definition 3.32) has a uniform radius `ε > 0`: every same-time point at slice distance `< ε`
from a point of `K` lies in `V`. The proof uses only the definition of openness by small
parabolic balls, the containment `P*(x₁, r₁) ⊆ P*(x₂, r₁ + r₂)` for `x₁ ∈ P*(x₂, r₂)`
(journal Proposition 3.29) and compactness.
-/

set_option autoImplicit false
open Set Filter
open scoped NNReal Topology
universe u
namespace Bamler.MetricFlow

variable {I : Set ℝ}

/-- **Uniform slice balls.** If every parabolic ball of `F` is admissible, a compact `K` inside
an open `V` has a uniform radius `ε > 0` such that every same-time point at slice distance
`< ε` from a point of `K` lies in `V`. -/
theorem exists_sliceBall_subset_of_isCompact (F : MetricFlow.{u} I)
    (hadm : ∀ (x : F.SpaceTime) (r : ℝ≥0), (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ I)
    {K V : Set F.SpaceTime} (hK : IsCompact K) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ K, ∀ w : F.Slice x.time, dist w x.point < ε →
      (⟨x.time, w⟩ : F.SpaceTime) ∈ V := by
  have hev : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ K, ∀ w : F.Slice x.time, dist w x.point < ε →
      (⟨x.time, w⟩ : F.SpaceTime) ∈ V := by
    refine hK.eventually_forall_of_forall_eventually fun y hy => ?_
    obtain ⟨r, hr, hVr⟩ := (F.isOpen_natural_iff V).1 hV y (hKV hy)
    have hr2 : 0 < r / 2 := half_pos hr
    have hball : F.parabolicBall y (r / 2) (hadm y _) ∈ 𝓝 y :=
      F.parabolicBall_mem_nhds y (r / 2) hr2 (hadm y _)
    have hnum : Iio ((r / 2 : ℝ≥0) : ℝ) ∈ 𝓝 (0 : ℝ) :=
      Iio_mem_nhds (by exact_mod_cast hr2)
    filter_upwards [prod_mem_nhds hnum hball] with p hp w hw
    obtain ⟨hp1, hp2⟩ := hp
    have hw' : w ∈ Metric.ball p.2.point ((r / 2 : ℝ≥0) : ℝ) :=
      Metric.mem_ball.2 (hw.trans hp1)
    have h1 : (⟨p.2.time, w⟩ : F.SpaceTime) ∈ F.parabolicBall p.2 (r / 2) (hadm p.2 _) :=
      F.slice_ball_subset_parabolicBall p.2.time p.2.point (r / 2) (hadm p.2 _) ⟨w, hw', rfl⟩
    have h2 := F.parabolicBall_subset_of_mem p.2 y (r / 2) (r / 2) (hadm p.2 _) (hadm y _)
      (hadm y _) hp2 h1
    exact hVr (r / 2 + r / 2) (by positivity) (by rw [add_halves]) (hadm y _) h2
  obtain ⟨δ, hδ, hδV⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, half_pos hδ, hδV ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
  exact half_lt_self hδ

end Bamler.MetricFlow
