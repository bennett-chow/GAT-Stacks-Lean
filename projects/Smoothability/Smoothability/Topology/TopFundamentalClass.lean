/-
Copyright (c) 2026 Smoothability contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Smoothability contributors
-/
module

public import Smoothability.Topology.TopOrientationFamily
public import Smoothability.Topology.TopFundamentalClassGluing
public import IndexTheory.Donaldson.Model4
public import IndexTheory.Donaldson.IntersectionForm

/-! # Actual fundamental classes of closed simply connected topological manifolds -/

public section

noncomputable section

open CategoryTheory Set Filter Bundle
open DifferentialGeometry.Topology
open scoped Topology

namespace Smoothability.TopOrientation

universe u

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
  [SimplyConnectedSpace X]

/-- The locally constant family obtained by lifting the generator cover is locally
realized by actual compactly supported relative homology classes. -/
theorem exists_locally_realized_generator_family :
    ∃ μ : ∀ x : X, integralLocalHomology (Module.finrank ℝ E) x,
      (∀ x, Function.Bijective (fun z : ℤ => z • μ x)) ∧
      ∀ p : X, ∃ L : Set X, IsCompact L ∧ p ∈ interior L ∧
        ∃ a : integralRelativeHomology (Module.finrank ℝ E) Lᶜ, ∀ y (hy : y ∈ L),
          pointRestriction (Module.finrank ℝ E) L y hy a = μ y := by
  let : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace E X
  obtain ⟨c, hc⟩ := exists_integralLocalHomology_generator (0 : E)
  obtain ⟨μ, hμ⟩ := exists_generator_family_of_simplyConnected
    (X := X) (Module.finrank ℝ E) ⟨c, hc⟩
  refine ⟨fun x => (μ x).val, fun x => (μ x).property, ?_⟩
  intro p
  obtain ⟨U, hUs, hUo, hpU, hcoord⟩ := hμ p
  obtain ⟨K, hKs, _, hpK, a, ha⟩ := exists_compact_normalized_class
    (Module.finrank ℝ E) p p (mem_chart_source E p)
    (chartNormalization (Module.finrank ℝ E) p p (mem_chart_source E p) (μ p))
  obtain ⟨L, hLc, hpL, hLUK⟩ :=
    exists_compact_subset (hUo.inter isOpen_interior) ⟨hpU, hpK⟩
  have hLK : L ⊆ K := fun y hy => interior_subset (hLUK hy).2
  refine ⟨L, hLc, hpL, relativeRestriction (Module.finrank ℝ E) K L hLK a, ?_⟩
  intro y hy
  rw [pointRestriction_restrict]
  apply (chartNormalization (Module.finrank ℝ E) p y (hKs (hLK hy))).injective
  rw [ha y (hLK hy), hcoord y (hLUK hy).1]

variable [CompactSpace X]

/-- A closed simply connected topological manifold has an actual integral fundamental
class. Both the global generator and every local-generator condition are proved.
The hypotheses contain no smooth atlas, differentiability, or triangulability. -/
theorem exists_topological_fundamental_class :
    ∃ a : integralSingularHomology (Module.finrank ℝ E) X,
      Function.Bijective (fun z : ℤ => z • a) ∧
      ∀ x : X, Function.Bijective (fun z : ℤ =>
        z • integralAbsoluteToRelative (Module.finrank ℝ E) ({x}ᶜ : Set X) a) := by
  obtain ⟨μ, hgen, hlocal⟩ := exists_locally_realized_generator_family (E := E) (X := X)
  obtain ⟨a, ha, _, hga, _⟩ := exists_unique_absolute_generator_of_locally_realized_family
    (E := E) (Module.finrank ℝ E) le_rfl μ hgen hlocal
  refine ⟨a, hga, ?_⟩
  intro x
  rw [ha x]
  exact hgen x

end Smoothability.TopOrientation

namespace Smoothability

open IndexTheory.Donaldson

/-- Every closed simply connected topological four-manifold has the exact
local-generator fundamental class required by the actual intersection pairing. -/
theorem exists_fundamentalClass4 (M : Type) [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace Model4 M] [SimplyConnectedSpace M] :
    ∃ u : integralSingularHomology 4 M, IsFundamentalClass4 u := by
  have h := TopOrientation.exists_topological_fundamental_class (E := Model4) (X := M)
  have hdim : Module.finrank ℝ Model4 = 4 := finrank_euclideanSpace_fin
  rw [hdim] at h
  obtain ⟨u, _, hu⟩ := h
  exact ⟨u, hu⟩

end Smoothability
