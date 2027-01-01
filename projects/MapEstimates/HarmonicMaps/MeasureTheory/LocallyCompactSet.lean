/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Borel measurability of a locally compact subspace

A countable compact cover proves ambient measurability without assuming
that the subspace is closed.
-/

open Set

/-- Local compactness of the actual subspace gives a countable compact cover,
hence a measurable set in the ambient Borel space. -/
theorem measurableSet_of_locallyCompact_subspace
    {E : Type*} [TopologicalSpace E] [T2Space E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] (T : Set E) [LocallyCompactSpace T] :
    MeasurableSet T := by
  obtain ⟨K, hK, hcover⟩ :=
    (isSigmaCompact_iff_sigmaCompactSpace (s := T)).mpr
      (inferInstance : SigmaCompactSpace T)
  rw [← hcover]
  exact MeasurableSet.iUnion fun i => (hK i).measurableSet
