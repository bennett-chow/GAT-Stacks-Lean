/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.CoreAdjoint
import RicciFlow.Geometry.Operator.ParabolicChartSmoothness

/-! # The actual supplied kernel forward equation on the original core -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Analysis.Schauder
open RicciFlow.Geometry.Metric RicciFlow.Analysis.Parabolic.LocalCylinder
open scoped Manifold ContDiff BigOperators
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
    [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space M] [T2Space N] [CompactSpace N] in
/-- The same supplied kernel is smooth in the later original core variables on
every closed slab strictly after its earlier source, including the final time. -/
theorem later_core_contMDiffOn
    {K : KernelFunction N} {a b s c d : ℝ} (hK : KernelSmoothOn (I := J) K a b)
    (hs : a ≤ s) (hsc : s < c) (hdb : d ≤ b)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞) (y : N) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × U => K (Φ q.2).val q.1 y s) (Icc c d ×ˢ univ) := by
  have hmap : ContMDiff (𝓘(ℝ, ℝ).prod I)
      ((𝓘(ℝ, ℝ).prod J).prod (𝓘(ℝ, ℝ).prod J)) ∞
      (fun q : ℝ × U => ((q.1, (Φ q.2).val), (s, y))) :=
    (contMDiff_fst.prodMk
      (contMDiff_subtype_val.comp (Φ.contMDiff.comp contMDiff_snd))).prodMk contMDiff_const
  exact hK.contMDiffOn.comp hmap.contMDiffOn
    (fun q hq => ⟨hs, hsc.trans_le hq.1.1, hq.1.2.trans hdb⟩)

/-- The actual forward kernel derivative equals the original restricted metric
Laplacian through the same core map, with the final original time retained. -/
theorem later_core_hasDerivWithinAt
    (g : SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {K : KernelFunction N} {a b s t : ℝ} (hK : IsEvolvingHeatKernel G a b K)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : Diffeomorph.pullbackMetricCross ((G t).restrictOpen V) Φ = g.restrictOpen U)
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) (x : U) (y : N) :
    HasDerivWithinAt (fun r => K (Φ x).val r y s)
      (laplacian (LeviCivita (g.restrictOpen U)) (g.restrictOpen U)
        (fun z : U => K (Φ z).val t y s) x) (Icc s b) t := by
  have hsp : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun z => K z t y s) :=
    hK.smooth.contMDiffOn.comp_contMDiff
      ((contMDiff_const.prodMk contMDiff_id).prodMk (contMDiff_const (c := (s, y))))
      (fun _ => ⟨hs, hst, ht⟩)
  have hspV : ContMDiff J 𝓘(ℝ, ℝ) 2 (fun z : V => K z.val t y s) :=
    (hsp.of_le (by decide)).comp contMDiff_subtype_val
  have hlap := laplacian_core_eq_of_pullback_metric g (G t) U V Φ hmetric
    (fun z : V => K z.val t y s) x hspV.contMDiffAt
  rw [laplacian_restrictOpen (G t) V (fun z => K z t y s) hsp (Φ x)] at hlap
  simpa only [sliceLaplacian, ← hlap, Function.comp_def] using
    hK.forward s t hs hst ht (Φ x).val y

/-- The later core kernel satisfies the actual original Euclidean forward
cylinder equation on a closed slab separated from its source time. -/
theorem later_core_cylinder_equation
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {K : KernelFunction N} {a b s c d : ℝ} (hcd : c < d)
    (hK : IsEvolvingHeatKernel G a b K) (hs : a ≤ s) (hsc : s < c) (hdb : d ≤ b)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ t ∈ Icc c d,
      Diffeomorph.pullbackMetricCross ((G t).restrictOpen V) Φ = (g t).restrictOpen U)
    (y : N) (p : U)
    (z : ParabolicPoint (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))))
    (hz : z.time ∈ Icc c d)
    (hy : (toEuclidean (E := E)).symm z.space ∈ (extChartAt I p).target) :
    cylinderOperator c d (EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ)
      (fun t x => Matrix.of (fun i j => parabolicChartPrincipalCoefficient
        (fun r => (g r).restrictOpen U) p i j (parabolicPoint t x)))
      (fun t x => ∑ i, parabolicChartDriftCoefficient
        (fun r => (g r).restrictOpen U) p i (parabolicPoint t x) •
          EuclideanSpace.basisFun (Fin (Module.finrank ℝ E)) ℝ i)
      (parabolicEuclideanChartRepresentation I p
        (fun t x => K (Φ x).val t y s)) z.time z.space = 0 := by
  have hsp : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun x : U => K (Φ x).val z.time y s) :=
    (later_core_contMDiffOn hK.smooth hs hsc hdb U V Φ y).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun x => ⟨hz, mem_univ x⟩)
  rw [RicciFlow.Geometry.Operator.cylinderOperator_euclideanChart_eq_intrinsic
    c d (fun r => (g r).restrictOpen U) p _ z hsp hy]
  have hd := (later_core_hasDerivWithinAt (g z.time) G hK U V Φ
    (hmetric z.time hz) hs (hsc.trans_le hz.1) (hz.2.trans hdb)
      (euclideanChartPoint (I := I) p z) y).mono
    (Icc_subset_Icc hsc.le hdb)
  rw [hd.derivWithin (uniqueDiffOn_Icc hcd z.time hz), sub_self]
end RicciFlow.Analysis.Heat.Evolving
