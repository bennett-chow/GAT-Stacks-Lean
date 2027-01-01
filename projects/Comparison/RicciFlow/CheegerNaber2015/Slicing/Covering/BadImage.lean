/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Covering.BadBalls
import DifferentialGeometry.Geometry.Comparison.Distance.Continuity
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# Summing enlarged bad-ball image estimates

The disjoint balls from (1.39) permit one measure charge per selected ball in
(1.40). The estimate only requires outer volume for the images of those balls.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry
open Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
  {Y : Type*} [MeasurableSpace Y]

/-- A charge on each enlarged image, measured against its original ball, bounds
the entire bad image by the charge of the common enclosing region. -/
theorem measure_image_bad_balls_le_of_sixfold_charge (g : SmoothRiemannianMetric I M)
    (S : Set M) (s : M → ℝ) {b : ℝ} (hpos : ∀ x ∈ S, 0 < s x)
    (hbound : ∀ x ∈ S, s x ≤ b) (f : M → Y) (ν : Measure Y)
    (U : Set M) (hU : ∀ x ∈ S, riemannianBallOf g x (s x) ⊆ U)
    (K : ℝ≥0∞) :
    let : MeasurableSpace M := borel M
    ∀ V : Measure M,
      (∀ x ∈ S, ν (f '' riemannianBallOf g x (6 * s x)) ≤ K * V (riemannianBallOf g x (s x))) →
      ν (f '' (⋃ x ∈ S, riemannianBallOf g x (s x))) ≤ K * V U := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  dsimp only
  intro V hcharge
  obtain ⟨C, hC, hcount, hdis, hcov⟩ :=
    exists_disjoint_riemannian_balls_covering_sixfold g S s hpos hbound
  let : Countable C := hcount.to_subtype
  let big := fun y : C => f '' riemannianBallOf g y (6 * s y)
  let small := fun y => riemannianBallOf g y (s y)
  have hsub : f '' (⋃ x ∈ S, small x) ⊆ ⋃ y : C, big y := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨y, hy, hxy⟩ := hcov x hx
    exact mem_iUnion.mpr ⟨⟨y, hy⟩, z, hxy hz, rfl⟩
  have hm (x : M) : MeasurableSet (small x) :=
    (isOpen_lt (continuous_riemannianEDist g x) continuous_const).measurableSet
  calc
    ν (f '' (⋃ x ∈ S, small x)) ≤ ν (⋃ y : C, big y) := measure_mono hsub
    _ ≤ ∑' y : C, ν (big y) := measure_iUnion_le _
    _ ≤ ∑' y : C, K * V (small y) := ENNReal.tsum_le_tsum fun y => hcharge y (hC y.property)
    _ = K * V (⋃ x ∈ C, small x) := by
      rw [measure_biUnion hcount hdis (fun x _ => hm x), ENNReal.tsum_mul_left]
    _ ≤ K * V U := mul_le_mul_right (measure_mono (iUnion₂_subset fun x hx => hU x (hC hx))) _

end DifferentialGeometry
