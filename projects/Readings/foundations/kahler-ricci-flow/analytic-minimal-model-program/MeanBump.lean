/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.StrictMeans

/-! # Spending part of the strict margin on a bump

If the worst drop of the mean of a bump is bounded by B times the
test scale, adding t times that bump can cost at most t B. A single
choice of t works at every point of the patch.
-/

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace Real

variable {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y] [T2Space Y]
  [OpensMeasurableSpace Y] {f a : Y → ℝ} {t B c : ℝ} {I : Type*} {D : I → LeviMean Y}

/-- Deduct the bump cost once, without charging the background a
second time. -/
theorem LeviMean.Tests.add_bump {d : LeviMean Y} (hf : d.Tests c f)
    (cf : ContinuousOn f d.carrier) (ca : ContinuousOn a d.carrier)
    (cost : a d.center - (∫ y, a y ∂d.μ) ≤ B * d.scale) (ht : 0 ≤ t) :
    d.Tests (c - t * B) (fun y => f y + t * a y) := by
  unfold LeviMean.Tests at *
  rw [integral_add (d.integrable cf) ((d.integrable ca).const_mul _), integral_const_mul]
  linarith only [hf, mul_le_mul_of_nonneg_left cost ht]

/-- At every interior point use a neighborhood small enough to keep
the test carrier inside the chart on which the bump is controlled. -/
theorem HasMeanBoundAt.add_bump {V : Set Y} {x : Y}
    (h : HasMeanBoundAt D c x f) (hv : V ∈ 𝓝 x) (ca : ContinuousOn a V)
    (cost : ∀ i, (D i).carrier ⊆ V →
      a (D i).center - (∫ y, a y ∂(D i).μ) ≤ B * (D i).scale)
    (ht : 0 ≤ t) (small : t * B < c) : HasStrictMeans D x (fun y => f y + t * a y) := by
  obtain ⟨U, hu, cf, test⟩ := h
  refine ⟨c - t * B, sub_pos.mpr small, U ∩ V, inter_mem hu hv, ?_, fun i hi => ?_⟩
  · exact (cf.mono inter_subset_left).add (continuousOn_const.mul (ca.mono inter_subset_right))
  · have subU := hi.trans inter_subset_left
    have subV := hi.trans inter_subset_right
    exact (test i subU).add_bump (cf.mono subU) (ca.mono subV) (cost i subV) ht

/-- Choose the approximation tolerance smaller than both the uniform
error budget and the budget allowed by the strict margin. -/
theorem exists_bump_tolerance {ε : ℝ} (he : 0 < ε) (hc : 0 < c) (hb : 0 ≤ B) :
    ∃ δ : ℝ, 0 < δ ∧ 6 * δ ≤ ε ∧ 2 * δ * B < c := by
  let δ := min (ε / 6) (c / (2 * (B + 1)))
  have pos : 0 < δ := by unfold δ; positivity
  have lo : δ ≤ ε / 6 := min_le_left _ _
  have hi : δ * (2 * (B + 1)) ≤ c :=
    (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  exact ⟨δ, pos, by linarith, by linarith⟩

end Real
