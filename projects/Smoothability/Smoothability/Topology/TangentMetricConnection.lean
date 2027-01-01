/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ActualTangentSpinLift
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Regularity

/-! # The Levi-Civita connection of the original tangent Spin metric

The explicit original metric supplies the sanctioned RiemannianBundle instance.
Its fibre topology is unchanged; no different metric or model norm is selected.
This constructs a tangent connection, not yet its associated Spin connection.
-/

public section
noncomputable section
open Bundle NormedSpace
open scoped Bundle Manifold ContDiff

namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Levi-Civita differentiation for exactly the original tangent metric.
The required finite dimension follows from the original rank-four condition. -/
@[expose] def tangentMetricConnection (s : TangentSpinLift I M) :
    CovariantDerivative I F (TangentSpace I : M → Type) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  exact CovariantDerivative.leviCivitaConnection I M

/-- The original tangent connection is smooth, with the original total-space atlas. -/
theorem tangentMetricConnection_contMDiff (s : TangentSpinLift I M) :
    CovariantDerivative.ContMDiffCovariantDerivative s.tangentMetricConnection ∞ := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  change CovariantDerivative.ContMDiffCovariantDerivative
    (CovariantDerivative.leviCivitaConnection I M) ∞
  infer_instance

/-- Its product rule uses the original metric, on all actual tangent vectors. -/
theorem tangentMetricConnection_metric (s : TangentSpinLift I M) (x : M)
    (Y Z : ∀ y : M, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x)
    (hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Z y)) x) (v : TangentSpace I x) :
    mvfderiv I (fun y => s.metric.inner y (Y y) (Z y)) x v =
      s.metric.inner x (s.tangentMetricConnection Y x v) (Z x) +
        s.metric.inner x (Y x) (s.tangentMetricConnection Z x v) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  have hc := CovariantDerivative.isMetricCompatible_leviCivitaConnection (I := I) (M := M)
  have h := hc.mvfderiv_inner_eq (FiberBundle.extend F v) hY hZ
  have hi (y : M) (u w : TangentSpace I y) :
      inner ℝ u w = s.metric.inner y u w := rfl
  simp only [hi, FiberBundle.extend_apply_self] at h
  exact h

/-- The original tangent connection has zero torsion on differentiable fields. -/
theorem tangentMetricConnection_torsion_free (s : TangentSpinLift I M) (x : M)
    (Y Z : ∀ y : M, TangentSpace I y)
    (hY : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Y y)) x)
    (hZ : MDifferentiableAt I (I.prod 𝓘(ℝ, F))
      (fun y => TotalSpace.mk' F y (Z y)) x) :
    s.tangentMetricConnection Z x (Y x) - s.tangentMetricConnection Y x (Z x) =
      VectorField.mlieBracket I Y Z x := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  let _ : RiemannianBundle (TangentSpace I : M → Type) := ⟨s.metric.toRiemannianMetric⟩
  have hc := CovariantDerivative.torsion_leviCivitaConnection_eq_zero (I := I) (M := M)
  exact ((CovariantDerivative.leviCivitaConnection I M).torsion_eq_zero_iff.mp hc) hY hZ

end Smoothability.TangentSpinLift
