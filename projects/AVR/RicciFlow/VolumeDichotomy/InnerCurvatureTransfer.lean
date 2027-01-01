/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.BoundedCurvatureTransfer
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
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N]

omit [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N] in
/-- The original extension-metric jets control actual curvature at the images,
including all four independently chosen model-unit tangent vectors. -/
theorem InnerKernelComparison.eventually_closed_scalar_Rm_lt
    {l h : ℝ} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (cmp : InnerKernelComparison l h G g Φ) (hlh : l ≤ h)
    (hG : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(G z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))) (Icc l h ×ˢ univ))
    {C : Set M} (hC : IsCompact C) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s ∈ Icc l h, ∀ x ∈ C,
      x ∈ (Φ j).source ∧
      |metricScalarAt (g j s) (Φ j x) - metricScalarAt (G s) x| < ε ∧
      ∀ u v w z : TangentSpace 𝓘(ℝ, E) x,
        (G s).inner x u u = 1 → (G s).inner x v v = 1 →
        (G s).inner x w w = 1 → (G s).inner x z z = 1 →
        |metricRm04StandardAt (g j s) (Φ j x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x u)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x v)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x w)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x z) -
          metricRm04StandardAt (G s) x u v w z| < ε := by
  filter_upwards [eventually_uniform_scalar_Rm_lt cmp.reference G cmp.extensionMetric
    hlh hG hC (cmp.jets C hC 2) hε,cmp.agrees C hC] with j hj hag
  obtain ⟨U,hU,hCU,hsource,hm⟩ := hag
  let O : TopologicalSpace.Opens M := ⟨U,hU⟩
  intro s hs x hx
  have hxU : x ∈ O := hCU hx
  have hscalar := metricScalarAt_eq_of_partialDiffeomorph_inner
    (cmp.extensionMetric j s) (g j s) (Φ j) O hsource (hm s hs) hxU
  have hcompare := hj s hs x hx
  refine ⟨hsource hxU,?_,?_⟩
  · simpa only [hscalar] using hcompare.1
  · intro u v w z hu hv hw hz
    have heq := metricRm04StandardAt_eq_of_partialDiffeomorph_restriction
      (Φ j) O hsource (cmp.extensionMetric j s) (g j s)
      (fun y => hm s hs y y.property) ⟨x,hxU⟩ u v w z
    simpa only [heq] using hcompare.2 u v w z hu hv hw hz
omit [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M] [ConnectedSpace N] in
/-- The original extension-metric jets control actual curvature at the images,
including all four independently chosen model-unit tangent vectors. -/
theorem InnerKernelComparison.eventually_closed_scalar_Rm_bounded_lt
    {l h : ℝ} {G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {g : ℕ → ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N}
    {Φ : ℕ → PartialDiffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) M N ∞}
    (cmp : InnerKernelComparison l h G g Φ) (hlh : l ≤ h)
    (hG : ContMDiffOn (𝓘(ℝ).prod 𝓘(ℝ, E))
      (𝓘(ℝ, E).prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun z : ℝ × M => (⟨z.2,(G z.1).inner z.2⟩ : Bundle.TotalSpace
        (E →L[ℝ] E →L[ℝ] ℝ) (fun x => TangentSpace 𝓘(ℝ, E) x →L[ℝ]
          TangentSpace 𝓘(ℝ, E) x →L[ℝ] ℝ))) (Icc l h ×ˢ univ))
    {C : Set M} (hC : IsCompact C) {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ s ∈ Icc l h, ∀ x ∈ C,
      x ∈ (Φ j).source ∧
      |metricScalarAt (g j s) (Φ j x) - metricScalarAt (G s) x| < ε ∧
      ∀ v : Fin 4 → TangentSpace 𝓘(ℝ, E) x,
        (∀ k, (G s).inner x (v k) (v k) ≤ B) →
        |metricRm04StandardAt (g j s) (Φ j x)
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 0))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 1))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 2))
          (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (Φ j) x (v 3)) -
          metricRm04StandardAt (G s) x (v 0) (v 1) (v 2) (v 3)| < ε := by
  filter_upwards [eventually_uniform_scalar_Rm_bounded_lt cmp.reference G cmp.extensionMetric
    hlh hG hC (cmp.jets C hC 2) hB hε,cmp.agrees C hC] with j hj hag
  obtain ⟨U,hU,hCU,hsource,hm⟩ := hag
  let O : TopologicalSpace.Opens M := ⟨U,hU⟩
  intro s hs x hx
  have hxU : x ∈ O := hCU hx
  have hscalar := metricScalarAt_eq_of_partialDiffeomorph_inner
    (cmp.extensionMetric j s) (g j s) (Φ j) O hsource (hm s hs) hxU
  have hcompare := hj s hs x hx
  refine ⟨hsource hxU,?_,?_⟩
  · simpa only [hscalar] using hcompare.1
  · intro v hv
    have heq := metricRm04StandardAt_eq_of_partialDiffeomorph_restriction
      (Φ j) O hsource (cmp.extensionMetric j s) (g j s)
      (fun y => hm s hs y y.property) ⟨x,hxU⟩ (v 0) (v 1) (v 2) (v 3)
    simpa only [heq] using hcompare.2 v hv
end RicciFlow.VolumeDichotomy
