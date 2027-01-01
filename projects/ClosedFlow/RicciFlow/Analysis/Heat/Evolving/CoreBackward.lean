/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreAdjoint

/-! # The actual core kernel in increasing reverse time -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric.Family
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {J : ModelWithCorners ℝ F H'} [J.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N] [CompactSpace N]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [I.Boundaryless] [J.Boundaryless]
    [T2Space M] [T2Space N] [CompactSpace N]
    [IsManifold I ∞ M] [IsManifold J ∞ N] in
/-- The same supplied kernel is jointly smooth after reflecting its earlier
time and pulling back through the fixed core map, through the original earliest
time. The later pole remains arbitrary. -/
theorem earlier_core_backward_contMDiffOn
    {K : KernelFunction N} {a b T c d : ℝ} (hK : KernelSmoothOn (I := J) K a b)
    (hT : T ≤ b) (had : a ≤ -d) (hcT : -c < T)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (x : N) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × U => K x T (Φ q.2).val (-q.1)) (Icc c d ×ˢ univ) := by
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod J) ∞
      (fun q : ℝ × U => (-q.1, (Φ q.2).val)) :=
    contMDiff_fst.neg.prodMk
      (contMDiff_subtype_val.comp (Φ.contMDiff.comp contMDiff_snd))
  exact (hK.contMDiffOn_fixed_pole hT x).comp hmap.contMDiffOn
    (fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, mem_univ _⟩)

/-- Reflecting the actual core adjoint equation gives a forward parabolic
within-time equation with the original volume-rate potential. The terminal
reverse-time face may be the original earliest time; no future extension is used. -/
theorem earlier_core_backward_hasDerivWithinAt
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {K : KernelFunction N} {a b T c d τ : ℝ} (hab : a < b)
    (hG : LocallySmoothOn G (Icc a b)) (hK : IsEvolvingHeatKernel G a b K)
    (hT : T ≤ b) (had : a ≤ -d) (hcT : -c < T) (hτ : τ ∈ Icc c d)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ r ∈ Icc a b,
      Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ = (g r).restrictOpen U)
    (x : N) (y : U) :
    HasDerivWithinAt (fun r => K x T (Φ y).val (-r))
      (laplacian (LeviCivita ((g (-τ)).restrictOpen U)) ((g (-τ)).restrictOpen U)
        (fun z : U => K x T (Φ z).val (-τ)) y +
        volumeRateWithin g a b (-τ) y.val * K x T (Φ y).val (-τ)) (Icc c d) τ := by
  have hs : a ≤ -τ := by linarith [hτ.2]
  have hst : -τ < T := by linarith [hτ.1]
  have hd := earlier_core_hasDerivWithinAt g G hab hG hK U V Φ hmetric hs hst hT x y
  have hmap : MapsTo (fun r : ℝ => -r) (Icc c d) (Icc a T) := by
    intro r hr
    exact ⟨by linarith [hr.2], by linarith [hr.1]⟩
  have hh := hd.comp τ (hasDerivAt_neg τ).hasDerivWithinAt hmap
  convert hh using 1 <;> first | rfl | ring
end RicciFlow.Analysis.Heat.Evolving
