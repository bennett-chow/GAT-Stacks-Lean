/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.GroupTheory.Nilpotent

/-! # Simply connected nilpotent real Lie groups

The bundle records the ordinary smooth group and finite-dimensional real
model. No exponential coordinates, chosen Lie algebra, metric or integration
construction is part of the data. Local compactness follows from the model.
-/

noncomputable section
open scoped Manifold ContDiff
universe u
namespace LieGroup

/-- An actual finite-dimensional Hausdorff simply connected nilpotent real
Lie group, with its model and smooth structure retained. -/
structure SimplyConnectedNilpotentGroup where
  /-- The finite-dimensional real tangent model. -/
  Model : Type u
  [modelNorm : NormedAddCommGroup Model]
  [modelScalar : NormedSpace ℝ Model]
  [modelFinite : FiniteDimensional ℝ Model]
  /-- The chart range carrying the model with corners. -/
  Chart : Type u
  [chartTopology : TopologicalSpace Chart]
  /-- The actual boundaryless manifold model. -/
  model : ModelWithCorners ℝ Model Chart
  [modelBoundaryless : model.Boundaryless]
  /-- The underlying simply connected nilpotent Lie group. -/
  Group : Type u
  [group : _root_.Group Group]
  [topology : TopologicalSpace Group]
  [chartedSpace : ChartedSpace Chart Group]
  [hausdorff : T2Space Group]
  [lieGroup : LieGroup model ∞ Group]
  [simplyConnected : SimplyConnectedSpace Group]
  [nilpotent : _root_.Group.IsNilpotent Group]

attribute [instance] SimplyConnectedNilpotentGroup.modelNorm
  SimplyConnectedNilpotentGroup.modelScalar SimplyConnectedNilpotentGroup.modelFinite
  SimplyConnectedNilpotentGroup.chartTopology SimplyConnectedNilpotentGroup.modelBoundaryless
  SimplyConnectedNilpotentGroup.group SimplyConnectedNilpotentGroup.topology
  SimplyConnectedNilpotentGroup.chartedSpace SimplyConnectedNilpotentGroup.hausdorff
  SimplyConnectedNilpotentGroup.lieGroup SimplyConnectedNilpotentGroup.simplyConnected
  SimplyConnectedNilpotentGroup.nilpotent

/-- Local compactness is a consequence of the actual finite-dimensional model. -/
instance SimplyConnectedNilpotentGroup.locallyCompactSpace (N : SimplyConnectedNilpotentGroup) :
    LocallyCompactSpace N.Group := by
  let _ : LocallyCompactSpace N.Chart := N.model.locallyCompactSpace
  exact ChartedSpace.locallyCompactSpace N.Chart N.Group

end LieGroup
