/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# First exit and actual frontier membership on a closed interval

## Attribution

Portions of this file are adapted from DifferentialGeometry
(https://github.com/qinz1yang/differential-geometry, version 0.1.5, revision
`fd2f07fba4c6c102ba626c59153ad98da8f0d442`), licensed under the Apache License 2.0; see `NOTICE` at
the repository root. Adapted declarations (DifferentialGeometry files relative to its
`DifferentialGeometry/` source directory): `exists_first_exit_Icc` from private `first_exit_open` in
`Geometry/Metric/LocalMetricBallContainment.lean`. Changes: continuity on `Icc 0 1` (`ContinuousOn`)
in place of continuity on `ℝ`, as a public lemma.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter
namespace IsOpen
/-- The first exit of a continuous curve from an open set on [0,1]. -/
theorem exists_first_exit_Icc
    {X : Type*} [TopologicalSpace X] {U : Set X}
    (hU : IsOpen U) {gamma : ℝ → X} (hgamma : ContinuousOn gamma (Icc 0 1))
    (hstart : gamma 0 ∈ U) (hend : gamma 1 ∉ U) :
    ∃ t ∈ Ioc (0 : ℝ) 1,
      (∀ s ∈ Ico (0 : ℝ) t, gamma s ∈ U) ∧ gamma t ∉ U := by
  let J := Icc (0 : ℝ) 1
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let gammaJ : J → X := fun t ↦ gamma t
  let A : Set J := gammaJ ⁻¹' Uᶜ
  have hgammaJ : Continuous gammaJ := continuousOn_iff_continuous_domRestrict.mp hgamma
  have hA : IsClosed A := hU.isClosed_compl.preimage hgammaJ
  have hAne : A.Nonempty := by
    refine ⟨⟨1, zero_le_one, le_rfl⟩, ?_⟩
    exact hend
  obtain ⟨t, htA, htmin⟩ :=
    hA.isCompact.exists_isMinOn hAne continuous_subtype_val.continuousOn
  have htNot : gamma (t : ℝ) ∉ U := htA
  have htne : (t : ℝ) ≠ 0 := by
    intro ht
    apply htNot
    simpa only [ht] using hstart
  have htpos : (0 : ℝ) < t := lt_of_le_of_ne t.property.1 (Ne.symm htne)
  refine ⟨t, ⟨htpos, t.property.2⟩, ?_, htNot⟩
  intro s hs
  by_contra hsNot
  let sJ : J := ⟨s, hs.1, hs.2.le.trans t.property.2⟩
  have hsA : sJ ∈ A := hsNot
  exact (not_le_of_gt hs.2) (htmin hsA)
/-- A first exit belongs to the actual topological boundary. -/
theorem mem_frontier_of_first_exit_Icc
    {X : Type*} [TopologicalSpace X] {U : Set X} (hU : IsOpen U)
    {gamma : ℝ → X} {t : ℝ} (ht : 0 < t)
    (hgamma : ContinuousOn gamma (Icc 0 t))
    (hstay : ∀ s ∈ Ico 0 t, gamma s ∈ U) (hexit : gamma t ∉ U) :
    gamma t ∈ frontier U := by
  have hc : ContinuousOn gamma (closure (Ico 0 t)) := by
    rw [closure_Ico ht.ne]
    exact hgamma
  have hm : MapsTo gamma (Ico 0 t) U := hstay
  have htcl : t ∈ closure (Ico 0 t) := by rw [closure_Ico ht.ne]; exact ⟨ht.le,le_rfl⟩
  exact ⟨hm.closure_of_continuousOn hc htcl,by simpa only [hU.interior_eq] using hexit⟩

end IsOpen
