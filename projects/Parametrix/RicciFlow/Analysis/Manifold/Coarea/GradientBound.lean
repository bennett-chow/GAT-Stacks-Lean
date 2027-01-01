/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.Manifold.Coarea.Parametric

/-! # A produced global bound for the actual compactly supported smooth gradient -/
set_option autoImplicit false
noncomputable section
open Set Manifold DifferentialGeometry DifferentialGeometry.Geometry.Operator
open scoped ContDiff Manifold Topology
namespace RicciFlow.Analysis.Manifold.Coarea

/-- A smooth compactly supported scalar function has a positive global bound
for its actual metric-gradient norm. No completeness or compact ambient space
is required. -/
theorem exists_pos_metricGradientNorm_bound
    {n : ℕ} {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (n + 1))) H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hc : HasCompactSupport f) :
    ∃ L : ℝ, 0 < L ∧ ∀ x,
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x)) ≤ L := by
  have hK : HasCompactSupport (fun x =>
      Real.sqrt (g.inner x (gradientFun g f x) (gradientFun g f x))) := by
    apply HasCompactSupport.intro hc
    intro x hx
    have he : f =ᶠ[𝓝 x] (fun _ : M => (0 : ℝ)) :=
      notMem_tsupport_iff_eventuallyEq.mp hx
    have hg : gradientFun g f x = 0 := by
      apply gradientFun_eq_zero_of_mfderiv_eq_zero
      rw [he.mfderiv_eq]
      simp only [mfderiv_const, ContinuousLinearMap.comp_zero]
    rw [hg, map_zero, Real.sqrt_zero]
  obtain ⟨C, hC⟩ := (continuous_metricGradientNorm g hf).bddAbove_range_of_hasCompactSupport hK
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro x
  exact (hC (mem_range_self x)).trans (le_max_left _ _)

end RicciFlow.Analysis.Manifold.Coarea
