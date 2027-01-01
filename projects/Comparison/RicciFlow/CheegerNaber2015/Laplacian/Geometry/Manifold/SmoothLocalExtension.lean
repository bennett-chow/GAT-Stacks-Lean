/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Geometry.Manifold.Metrizable

/-! Global smooth scalar representatives near closed subsets of a smooth domain. -/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A locally Cn scalar function has a global Cn representative near any closed
subset of its open domain, for every finite order and for smooth functions. -/
theorem exists_contMDiff_eq_near_closed_of_contMDiffOn_order
    (n : ℕ∞) {f : M → ℝ} {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) n f U) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) n F ∧
      ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace I M
  let : NormalSpace M := inferInstance
  obtain ⟨ψ, hψ0, hψ1, _⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I
    hU.isClosed_compl hK (by exact disjoint_compl_left_iff.mpr hKU) (n := n)
  have hsupp : tsupport (ψ : M → ℝ) ⊆ U := by
    intro x hx
    by_contra hxu
    have hev : (ψ : M → ℝ) =ᶠ[𝓝 x] 0 := hψ0.filter_mono (nhds_le_nhdsSet hxu)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hev) hx
  refine ⟨fun x => ψ x * f x, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro x hx
    have hxU := hsupp (tsupport_mul_subset_left hx)
    exact ψ.contMDiff.contMDiffAt.mul (hf.contMDiffAt (hU.mem_nhds hxU))
  · intro x hx
    have hev : ∀ᶠ y in 𝓝 x, ψ y = 1 := hψ1.filter_mono (nhds_le_nhdsSet hx)
    filter_upwards [hev] with y hy
    rw [hy, one_mul]

/-- A locally smooth scalar function has a global smooth representative on a
neighborhood of any closed subset of its open domain. -/
theorem exists_contMDiff_eq_near_closed_of_contMDiffOn
    {f : M → ℝ} {K U : Set M} (hK : IsClosed K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧
      ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  exact exists_contMDiff_eq_near_closed_of_contMDiffOn_order (⊤ : ℕ∞) hK hU hKU hf
