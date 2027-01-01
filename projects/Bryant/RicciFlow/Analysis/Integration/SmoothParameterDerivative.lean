/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.ParameterDerivatives
import DifferentialGeometry.Analysis.Integration.Integral.CompactSupportDerivative
/-! # Time derivatives of compact smooth parameter integrals -/
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open Set Filter MeasureTheory
open scoped Topology Manifold ContDiff
namespace DifferentialGeometry.Analysis
variable {F G X V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  [TopologicalSpace X] [ChartedSpace G X] [IsManifold J ∞ X]
  [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]

/-- Joint smoothness on an open parameter interval supplies differentiation
under the fixed finite measure on a compact sample manifold, for any normed real target. -/
theorem hasDerivAt_integral_of_contMDiffOn
    (μ : Measure X) [IsFiniteMeasure μ] {S : Set ℝ} (hS : IsOpen S)
    (k : ℝ × X → V)
    (hk : ContMDiffOn (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, V) ∞ k (S ×ˢ univ))
    {t : ℝ} (ht : t ∈ S) :
    HasDerivAt (fun r => ∫ y, k (r,y) ∂μ)
      (∫ y, deriv (fun r => k (r,y)) t ∂μ) t := by
  have hd : ContinuousOn (fun q : ℝ × X => deriv (fun r => k (r,q.2)) q.1)
      (S ×ˢ univ) := by
    intro q hq
    have h := ((hk.contMDiffAt ((hS.prod isOpen_univ).mem_nhds hq)).fderiv_fst
      (m := ∞) (by simp)).continuousAt.clm_apply (continuousAt_const (y := (1 : ℝ)))
    exact h.continuousWithinAt
  apply hasDerivAt_integral_of_compact_support (μ := μ) hS isCompact_univ
    (fun _ _ _ h => (h (mem_univ _)).elim) hk.continuousOn hd _ ht
  intro r hr y
  have hs : ContDiffOn ℝ ∞ (fun q => k (q,y)) S :=
    (hk.comp (contMDiffOn_id.prodMk contMDiffOn_const)
      (fun _ h => ⟨h,mem_univ _⟩)).contDiffOn
  exact ((hs.contDiffAt (hS.mem_nhds hr)).differentiableAt (by simp)).hasDerivAt
end DifferentialGeometry.Analysis
