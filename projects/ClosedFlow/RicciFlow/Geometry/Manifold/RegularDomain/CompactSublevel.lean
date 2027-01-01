/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import DifferentialGeometry.Topology.Manifold.Sard

/-! # Compact regular subdomains inside an open manifold region -/

noncomputable section
open Set Filter Function
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Manifold
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

omit [I.Boundaryless] in
/-- A smooth compact cutoff is one near the prescribed compact set and has its
whole closed support inside the prescribed open region. -/
theorem exists_smooth_compact_cutoff {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ U ∧ (∀ᶠ x in 𝓝ˢ K, χ x = 1) ∧ ∀ x, χ x ∈ Icc 0 1 := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
  obtain ⟨χ, hχ, hzero, hrange⟩ :=
    exists_contMDiffMap_one_nhds_of_subset_interior (I := I) (n := ⊤) hK.isClosed hKL
  have hsupport : tsupport (fun x => χ x) ⊆ L := by
    apply closure_minimal _ hL.isClosed
    intro x hx
    by_contra hxl
    exact hx (hzero x hxl)
  exact ⟨χ, χ.contMDiff, hL.of_isClosed_subset isClosed_closure hsupport,
    hsupport.trans hLU, hχ, hrange⟩

/-- Every compact set in an open region lies strictly inside an actual compact
regular sublevel contained in that region. No metric or curvature assumption is
required, and the manifold universe is unrestricted. -/
theorem exists_compact_regular_sublevel {K U : Set M}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (f : M → ℝ) (a : ℝ), ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ HasCompactSupport f ∧
      a ∈ Ioo (-1) 0 ∧ K ⊆ {x | f x < a} ∧ IsCompact {x | f x ≤ a} ∧
      {x | f x ≤ a} ⊆ U ∧ (∀ x, f x = a → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0) := by
  obtain ⟨χ, hχ, hc, hs, hone, _⟩ := exists_smooth_compact_cutoff (I := I) hK hU hKU
  have hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x => -χ x) := hχ.neg
  have hfc : HasCompactSupport (fun x => -χ x) := hc.neg
  obtain ⟨a, ha, hreg⟩ := hf.exists_regular_value_of_hasCompactSupport hfc
    (show (-1 : ℝ) < 0 by norm_num)
  have hsub : {x | -χ x ≤ a} ⊆ tsupport χ := by
    intro x hx
    apply subset_tsupport χ
    intro hz
    have : -χ x ≤ a := hx
    simp only [hz, neg_zero] at this
    exact (not_le_of_gt ha.2) this
  refine ⟨(fun x => -χ x), a, hf, hfc, ha, ?_, ?_, hsub.trans hs, hreg⟩
  · intro x hx
    change -χ x < a
    rw [hone.self_of_nhdsSet x hx]
    exact ha.1
  · exact hc.of_isClosed_subset (isClosed_le hf.continuous continuous_const) hsub
end RicciFlow.Geometry.Manifold
