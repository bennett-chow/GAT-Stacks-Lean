/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Slicing.Covering.SlicingTheorem

/-! The unconditional dimension-two case of Theorem 1.23. -/

noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal

namespace DifferentialGeometry

open Geometry.Riemannian

local notation "Euc" n => EuclideanSpace ℝ (Fin n)
local notation "Eucl" n => 𝓘(ℝ, EuclideanSpace ℝ (Fin n))

/-- In dimension two the target has a single point. The entire target meets
all three slicing conclusions for every positive accuracy. -/
theorem isSlicingGoodValueSet_dimension_two {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc 2) M] [IsManifold (Eucl 2) ∞ M] [T2Space M]
    [T2Space (TangentBundle (Eucl 2) M)] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric (Eucl 2) M) (hg : RiemannianMetricComplete g)
    (p : M) (u : Fin 0 → M → ℝ) {ε : ℝ} (hε : 0 < ε) :
    IsSlicingGoodValueSet g p u ε univ := by
  let : NeZero (Module.finrank ℝ (Euc 2)) := ⟨by simp⟩
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  have hT : Metric.ball (euclideanTuple u p) 1 = univ := by
    ext y
    rw [Subsingleton.elim y (euclideanTuple u p)]
    simp
  have hself : p ∈ riemannianBallOf g p 1 := by
    change riemannianEDistOf g p p < ENNReal.ofReal 1
    rw [riemannianEDistOf_self]
    norm_num
  unfold IsSlicingGoodValueSet
  dsimp only
  rw [hT]
  refine ⟨Subset.rfl, MeasurableSet.univ, by linarith, fun y _ => ⟨p, hself, Subsingleton.elim _ _⟩,
    ?_⟩
  intro x _ _ r hr _
  obtain ⟨h0, hfin⟩ := riemannianBall_volume_ne_zero_ne_top g hg x hr
  exact ⟨1, isUnit_one, Matrix.blockTriangular_one, fun i => i.elim0,
    ⟨hr, hε, h0, hfin, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩⟩

end DifferentialGeometry
