/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.ClosedSlices
import RicciFlow.Analysis.Elliptic.CurveTest
import RicciFlow.Analysis.Elliptic.StrictMeans

/-! # Spatial weak inequalities from horizontal holomorphic disks -/

open Set Filter Function MeasureTheory
open scoped Topology

namespace Real

variable {Y I E : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {J : Type*}

/-- In a sufficiently small neighborhood, each spatial test lifts
to a disk of the joint chart at any interior parameter. -/
def HasSliceCurves (D : J → LeviMean Y) (A : E →L[ℝ] E) (b : I → E → E → ℝ)
    (U : I → Set E) (ι : I → E → Y) (S : Set Y) (R : ℝ) : Prop :=
  ∀ y ∈ S, ∃ N ∈ 𝓝 y, ∀ j, (D j).carrier ⊆ N → ∃ i,
    ∀ r : ℝ, |r| < R → (D j).IsCurveTest A (b i) (U i) R (fun p => ι i p.1)
      (fun _ => 0) {p | p.2.1 = r}

variable [BorelSpace Y] [T2Space Y] {D : J → LeviMean Y}
  {R L : ℝ} {f : Y → ℝ → ℝ}

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {U : I → Set E}
  {A : E →L[ℝ] E} {b : I → E → E → ℝ} {ι : I → E → Y} {S : Set Y}

/-- The spatial mean hypotheses follow by restricting to horizontal
disks and using the parameter bound on the compact model. -/
theorem HasSliceCurves.weak (disks : HasSliceCurves D A b U ι S R)
    (hr : 0 < R) (sq : ∀ v, A (A v) = -v) (ho : ∀ i, IsOpen (U i))
    (hi : ∀ i, Continuous (ι i)) (cf : ∀ r, Continuous (fun y => f y r))
    (lip : ∀ y r s, |f y r - f y s| ≤ L * |r - s|)
    (current : ∀ i, HasPositiveJointCurrent μ (U i) R A (b i) (fun x => f (ι i x)))
    {r : ℝ} (h : |r| ≤ R) : ∀ y ∈ S, HasMeanBoundAt D 0 y (fun z => f z r) := by
  intro y hy
  obtain ⟨N, hn, test⟩ := disks y hy
  refine ⟨N, hn, (cf r).continuousOn, fun j hj => ?_⟩
  obtain ⟨i, slice⟩ := test j hj
  refine LeviMean.tests_closed_strip hr cf lip (fun s hs => ?_) h
  refine (slice s hs).passes sq (ho i) ((hi i).comp continuous_fst)
    continuous_const (cf s) (current i) ?_
  intro p hp _
  change p.2.1 = s at hp
  simp [hp]

end Real
