/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import RicciFlow.Analysis.Elliptic.SmoothChartMass
import RicciFlow.Analysis.Elliptic.SeparatedExtension
import RicciFlow.Analysis.Elliptic.ClosedProduct

/-! # Normalized product law from smooth chart data

The hypotheses are volume formulas for smooth potentials, uniform
density on the spatial side, and weak continuity of both operators.
There is no product identity for singular measures among them.
-/

open AddCircle Filter

namespace MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
  {n : ℕ} {p M : ℝ} {C : RegularMassChart X Y n}
  {μ : Measure X} {ν : Measure (AddCircle p × AddCircle p)}
  {P : Set (X → ℝ)} {m : (X → ℝ) → Measure X}
  {Q : Set (X × AddCircle p × AddCircle p → ℝ)}
  {q : (X × AddCircle p × AddCircle p → ℝ) → Measure (X × AddCircle p × AddCircle p)}

/-- The sum is admissible and has the required normalized measure
for each spatial potential given by the smooth density formula. -/
theorem RegularMassChart.HasProductVolumes.separated [SFinite ν]
    (vol : C.HasProductVolumes μ ν M Q q) {u : X → ℝ} {σ : Measure X}
    (spatial : C.HasSpatialVolume μ u σ) (hM : 0 < M)
    {b : AddCircle p × AddCircle p → ℝ} (hb : b ∈ flatPositive p M) :
    (fun y : X × AddCircle p × AddCircle p => u y.1 + b y.2) ∈ Q ∧
      q (fun y => u y.1 + b y.2) = σ.prod (normalizedFlatVolume ν M b) := by
  obtain ⟨mem, eq⟩ := vol _ (RegularMassChart.extends_sum spatial.1 hb.1)
    (RegularMassChart.smooth_sum spatial.2.1 hb.1) (spatial.nonneg_sum hb)
  exact ⟨mem, eq.trans (spatial.product_density hM hb)⟩

variable [TopologicalSpace X] [Fact (0 < p)]
  [BorelSpace (X × AddCircle p × AddCircle p)]
  [HasOuterApproxClosed (X × AddCircle p × AddCircle p)]

/-- Extend the smooth calculation by uniform approximation and weak
continuity. The spatial and product tests use the same sequence. -/
theorem IsProductMassOn.of_chart_volumes [IsFiniteMeasure ν]
    (dense : C.HasDenseSpatialVolumes μ P m) (vol : C.HasProductVolumes μ ν M Q q)
    (hm : IsLocalFixedMass P m) (hq : IsLocalFixedMass Q q)
    (weak : IsWeaklyContinuousMass P m) (closed : IsWeaklyContinuousMass Q q)
    (hM : 0 < M) :
    IsProductMassOn P (flatPositive p M) Q m (normalizedFlatVolume ν M) q := by
  refine IsProductMassOn.of_dense hm hq weak closed
    (fun _ hb => finite_normalizedFlatVolume hb ν) ?_
  intro u hu b hb
  obtain ⟨a, ha, data⟩ := dense u hu
  exact ⟨a, ha, fun j => ⟨(data j).1, vol.separated (data j).2 hM hb⟩⟩

end MeasureTheory
