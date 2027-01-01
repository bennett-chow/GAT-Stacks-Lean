/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Compact

/-! Compact smooth extension preserving the original local absolute bound. -/
noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- A bounded locally smooth function has a compact smooth extension agreeing
near any compact subset of its original open domain, with the SAME absolute
bound globally. No control of the original function outside that domain is used. -/
theorem exists_bounded_compact_contMDiff_eq_near
    {f : M → ℝ} {K U : Set M} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ x ∈ U, |f x| ≤ A) :
    ∃ F : M → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ F ∧ HasCompactSupport F ∧
      tsupport F ⊆ U ∧ (∀ x, |F x| ≤ A) ∧ ∀ x ∈ K, F =ᶠ[𝓝 x] f := by
  obtain ⟨χ, hχ, hχc, hχone, hχU, hχb⟩ :=
    DifferentialGeometry.Analysis.exists_mfd_bump (I := I) hK hU hKU
  let F := fun x => χ x * f x
  have hs : tsupport F ⊆ tsupport χ := tsupport_mul_subset_left
  refine ⟨F, ?_, hχc.mul_right, hs.trans hχU, ?_, ?_⟩
  · apply contMDiff_of_tsupport
    intro x hx
    exact hχ.contMDiffAt.mul (hf.contMDiffAt (hU.mem_nhds (hχU (hs hx))))
  · intro x
    by_cases hx : x ∈ tsupport χ
    · have hh := hχb (mem_range_self x)
      change |χ x * f x| ≤ A
      rw [abs_mul, abs_of_nonneg hh.1]
      exact (mul_le_mul_of_nonneg_left (hbound x (hχU hx)) hh.1).trans
        ((mul_le_mul_of_nonneg_right hh.2 hA).trans_eq (one_mul A))
    · change |χ x * f x| ≤ A
      rw [image_eq_zero_of_notMem_tsupport hx, zero_mul, abs_zero]
      exact hA
  · intro x hx
    filter_upwards [hχone.filter_mono (nhds_le_nhdsSet hx)] with y hy
    change χ y * f y = f y
    rw [show χ y = 1 from hy, one_mul]
