/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.IntrinsicCurvatureConvergence
import RicciFlow.VolumeDichotomy.ScalarRelativeTimeDerivative
import RicciFlow.VolumeDichotomy.CanonicalInnerKernelLimit
import DifferentialGeometry.Geometry.Curvature.Naturality.Pullback.PartialDiffeomorph

/-! Actual closed-source scalar and curvature comparison under the same maps
as the original canonical inner convergence. No heat-kernel input is used. -/
noncomputable section
open Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]

/-- Uniform intrinsic curvature derivative norm convergence on the actual
closed source at the exact comparison-map images. -/
theorem InnerKernelComparison.eventually_closed_curvature_derivative_abs_sub_lt
    {l h : ℝ} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (cmp : InnerKernelComparison l h G g Φ) (hlh : l ≤ h)
    (hG : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(G z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))) (Icc l h ×ˢ univ))
    {C : Set M} (hC : IsCompact C) (p : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s ∈ Icc l h, ∀ x ∈ C,
      x ∈ (Φ j).source ∧
      |curvDerivNorm p (g j s) (Φ j x)-curvDerivNorm p (G s) x| < ε := by
  filter_upwards [eventually_curvDerivNorm_abs_sub_lt cmp.reference G cmp.extensionMetric
    hlh hG cmp.jets hC p hε,cmp.agrees C hC] with j hj hag
  obtain ⟨U,hU,hCU,hsource,hm⟩ := hag
  intro s hs x hx
  refine ⟨hsource (hCU hx),?_⟩
  have heq := curvDerivNorm_eq_of_local_pullback
    (cmp.extensionMetric j s) (g j s) (Φ j) ⟨U,hU⟩ hsource (hm s hs) p ⟨x,hCU hx⟩
  rw [← heq]
  exact hj s hs x hx
end RicciFlow.VolumeDichotomy
