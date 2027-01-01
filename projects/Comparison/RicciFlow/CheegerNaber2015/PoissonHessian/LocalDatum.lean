/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Analysis.Calculus.Cutoff.Riemannian
import DifferentialGeometry.Analysis.Integration.L2.CompactSupport

/-! # Compact smooth extension preserving the bounds of an interior datum -/

noncomputable section
open Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PoissonHessian
open Analysis Integral.L2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

theorem exists_bounded_compact_smooth_datum {K U : Set M} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) {f : M → ℝ} (hf : ContMDiffOn I 𝓘(ℝ) ∞ f U)
    {A : ℝ} (hA : 0 ≤ A) (hb : ∀ x ∈ U, |f x| ≤ A) :
    ∃ F : compactlySupportedSmoothFunctions I M,
      (∀ x, |F.val x| ≤ A) ∧ ∀ x ∈ K, (F.val : M → ℝ) =ᶠ[𝓝 x] f := by
  obtain ⟨χ,hχ,hc,hone,hs,hr⟩ := exists_mfd_bump (I := I) hK hU hKU
  let F (x : M) := χ x * f x
  have hF : ContMDiff I 𝓘(ℝ) ∞ F := by
    apply contMDiff_of_tsupport
    intro x hx
    exact hχ.contMDiffAt.mul (hf.contMDiffAt (hU.mem_nhds (hs (tsupport_mul_subset_left hx))))
  refine ⟨⟨⟨F,hF⟩,hc.mul_right⟩,?_,?_⟩
  · intro x
    change |χ x * f x| ≤ A
    by_cases hx : x ∈ tsupport χ
    · rw [abs_mul,abs_of_nonneg (hr (mem_range_self x)).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hr (mem_range_self x)).2).trans (hb x (hs hx))
    · simpa only [image_eq_zero_of_notMem_tsupport hx,zero_mul,abs_zero] using hA
  · intro x hx
    filter_upwards [hone.filter_mono (nhds_le_nhdsSet hx)] with y hy
    change χ y * f y = f y
    change χ y = 1 at hy
    rw [hy,one_mul]

end DifferentialGeometry.PoissonHessian
