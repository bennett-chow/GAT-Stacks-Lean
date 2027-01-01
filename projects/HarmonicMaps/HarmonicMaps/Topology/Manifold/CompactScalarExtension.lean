/-
Copyright (c) 2026 HarmonicMaps contributors. All rights reserved.
No redistribution license has been selected.
Authors: HarmonicMaps contributors
-/
import DifferentialGeometry.Topology.Manifold.CompactCutoff

/-!
# Compact smooth scalar extensions

The extension agrees near the whole compact set and stays supported inside
the original smoothness region. The multiplication argument adapts
DifferentialGeometry Bundle/SmoothScalarGerm.lean at revision
10ddf1ae376ca4679fbeca5631e37de9f1a32342 under Apache License 2.0.
See LICENSES/DifferentialGeometry-Apache-2.0.txt and
LICENSES/DifferentialGeometry-NOTICE.txt; no upstream source is relicensed.
-/

noncomputable section
open Set Filter Function
open scoped ContDiff Manifold Topology

namespace DifferentialGeometry.Topology

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] [TopologicalSpace M] [ChartedSpace H M]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ M] [T2Space M]

/-- A scalar function smooth on an open set has a compact smooth extension
agreeing near any compact subset, with support still inside the open set. -/
theorem exists_contMDiff_compactExtension_near
    {f : M → ℝ} {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ F ∧ HasCompactSupport F ∧
      tsupport F ⊆ U ∧ F =ᶠ[𝓝ˢ K] f := by
  obtain ⟨χ, hχ, hχc, hχU, _, hχone⟩ := exists_contMDiff_cutoff_of_isCompact (I := I) hK hU hKU
  refine ⟨fun x => χ x * f x, ?_, hχc.mul_right,
    (tsupport_mul_subset_left (f := χ) (g := f)).trans hχU, ?_⟩
  · have hlocal := hχ.contMDiffOn.mul hf
    have hout : ContMDiffOn I 𝓘(ℝ) ∞ (fun x => χ x * f x) (tsupport χ)ᶜ := by
      apply (contMDiffOn_const (c := (0 : ℝ))).congr
      intro x hx
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]
    apply contMDiff_of_contMDiffOn_union_of_isOpen hlocal hout _ hU
      (isOpen_compl_iff.mpr (isClosed_tsupport χ))
    rw [Set.eq_univ_iff_forall]
    intro x
    by_cases hx : x ∈ tsupport χ
    · exact Or.inl (hχU hx)
    · exact Or.inr hx
  · filter_upwards [hχone] with x hx
    rw [show χ x = 1 from hx, one_mul]

end DifferentialGeometry.Topology
end
