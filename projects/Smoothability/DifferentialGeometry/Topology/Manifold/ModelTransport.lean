/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors

Selected from the producer source recorded in source-provenance.json.
The original producer file is unchanged.
-/
module

public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.HasGroupoid

/-! # Smooth change of manifold model -/

public section

noncomputable section
open Set
namespace DifferentialGeometry.Manifold

variable {H H' M : Type*} [TopologicalSpace H] [TopologicalSpace H']
  [TopologicalSpace M] [ChartedSpace H M]


@[expose, instance_reducible]
def chartedSpaceTransHomeomorph (e : H ≃ₜ H') : ChartedSpace H' M :=
  let _ : ChartedSpace H' H := e.toOpenPartialHomeomorph.singletonChartedSpace (by simp)
  ChartedSpace.comp H' H M


theorem chartAt_transHomeomorph (e : H ≃ₜ H') (x : M) :
    let _ := chartedSpaceTransHomeomorph (M := M) e
    chartAt H' x = (chartAt H x).trans e.toOpenPartialHomeomorph := rfl


end DifferentialGeometry.Manifold
