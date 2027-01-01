/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
module

public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Sets.Compacts
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Compact-open seminorms on continuous maps

The compact-open topology of continuous maps into a real normed space is generated
by the uniform norms of their restrictions to compact sets.
-/

@[expose] public section

noncomputable section
open TopologicalSpace

namespace ContinuousMap

variable {X V : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The uniform norm on a compact restriction, as a seminorm on continuous maps. -/
def compactSeminorm (K : Compacts X) : Seminorm ℝ C(X, V) :=
  (normSeminorm ℝ C(K, V)).comp
    (compCLM ℝ V ⟨Subtype.val, continuous_subtype_val⟩).toLinearMap

/-- Compact restriction seminorms evaluate to the actual uniform norm. -/
theorem compactSeminorm_apply (K : Compacts X) (f : C(X, V)) :
    compactSeminorm K f = ‖f.restrict (K : Set X)‖ := rfl

/-- The compact-open topology is the initial topology of restrictions to compact sets. -/
theorem compactOpen_eq_iInf_induced_compacts {Y : Type*} [TopologicalSpace Y] :
    (inferInstance : TopologicalSpace C(X, Y)) =
      ⨅ K : Compacts X, TopologicalSpace.induced
        (fun f : C(X, Y) => f.restrict (K : Set X)) inferInstance := by
  rw [ContinuousMap.compactOpen_eq_iInf_induced]
  apply le_antisymm
  · exact le_iInf fun K => iInf_le_of_le (K : Set X) (iInf_le _ K.isCompact)
  · exact le_iInf fun K => le_iInf fun hK => iInf_le _ (⟨K, hK⟩ : Compacts X)

/-- Uniform norms on all compact restrictions generate the compact-open topology. -/
theorem withSeminorms_compact :
    WithSeminorms (compactSeminorm (X := X) (V := V)) := by
  let q : SeminormFamily ℝ C(X, V) ((K : Compacts X) × Unit) :=
    SeminormFamily.sigma fun K _ => compactSeminorm (V := V) K
  have hq : WithSeminorms
      (topology := ⨅ K : Compacts X, TopologicalSpace.induced
        (fun f : C(X, V) => f.restrict (K : Set X)) inferInstance) q :=
    withSeminorms_iInf fun K =>
      LinearMap.withSeminorms_induced (norm_withSeminorms ℝ C(K, V))
        (compCLM ℝ V ⟨Subtype.val, continuous_subtype_val⟩).toLinearMap
  rw [← compactOpen_eq_iInf_induced_compacts] at hq
  exact hq.congr_equiv (Equiv.sigmaUnique _ _).symm

end ContinuousMap
