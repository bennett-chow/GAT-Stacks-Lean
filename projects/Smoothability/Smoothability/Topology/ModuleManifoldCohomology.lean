/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.ModuleCohomology
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Compact

/-! # Field-valued singular cohomology vanishes above manifold dimension -/

public section
noncomputable section
open CategoryTheory Limits
namespace Smoothability

/-- On an actual compact Hausdorff topological manifold, field-valued singular cohomology
vanishes above the dimension of the original local model. No smooth atlas is assumed. -/
theorem isZero_singularModuleCohomology_of_finrank_lt (k : Type) [Field k]
    (X E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace E X]
    [FiniteDimensional ℝ E] {n : ℕ} (hn : Module.finrank ℝ E < n) :
    IsZero (singularModuleCohomology k n X) := by
  have hz : IsZero (singularModuleHomology k n X) :=
    TauCeti.isZero_singularHomology_of_compactSpace (E := E) (M := X)
      (ModuleCat.of k k) rfl hn
  have : Subsingleton (singularModuleHomology k n X) := ModuleCat.subsingleton_of_isZero hz
  have : Subsingleton (singularModuleCohomology k n X) :=
    (singularModuleEvaluationEquiv n k).injective.subsingleton
  exact ModuleCat.isZero_of_subsingleton _

end Smoothability
