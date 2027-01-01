/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.CoreVolumeRate
import RicciFlow.Analysis.Heat.Evolving.KernelSmoothConsumer
import DifferentialGeometry.Geometry.Operator.Restriction

/-! # The actual supplied kernel adjoint equation on the original core -/

noncomputable section
open Set Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry.Metric RicciFlow.Geometry.Metric.Family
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

/-- The actual earlier-variable adjoint equation pulls back through the same
fixed core map, with the original metric Laplacian and original volume rate.
The later pole may lie anywhere on the target. No Ricci equation is imposed
on its added region, and the original earliest time is retained. -/
theorem earlier_core_hasDerivWithinAt
    (g : ℝ → SmoothRiemannianMetric I M) (G : ℝ → SmoothRiemannianMetric J N)
    {K : KernelFunction N} {a b s t : ℝ} (hab : a < b)
    (hG : LocallySmoothOn G (Icc a b)) (hK : IsEvolvingHeatKernel G a b K)
    (U : TopologicalSpace.Opens M) (V : TopologicalSpace.Opens N)
    (Φ : Diffeomorph I J U V ∞)
    (hmetric : ∀ r ∈ Icc a b,
      Diffeomorph.pullbackMetricCross ((G r).restrictOpen V) Φ = (g r).restrictOpen U)
    (hs : a ≤ s) (hst : s < t) (ht : t ≤ b) (x : N) (y : U) :
    HasDerivWithinAt (fun r => K x t (Φ y).val r)
      (-laplacian (LeviCivita ((g s).restrictOpen U)) ((g s).restrictOpen U)
        (fun z : U => K x t (Φ z).val s) y -
        volumeRateWithin g a b s y.val * K x t (Φ y).val s) (Icc a t) s := by
  have hsab : s ∈ Icc a b := ⟨hs, hst.le.trans ht⟩
  have hsp : ContMDiff J 𝓘(ℝ, ℝ) ∞ (fun z => K x t z s) :=
    (hK.smooth.contMDiffOn_fixed_pole ht x).comp_contMDiff
      (contMDiff_const.prodMk contMDiff_id) (fun z => ⟨⟨hs, hst⟩, mem_univ z⟩)
  have hspV : ContMDiff J 𝓘(ℝ, ℝ) 2 (fun z : V => K x t z.val s) :=
    (hsp.of_le (by decide)).comp contMDiff_subtype_val
  have hlap := laplacian_core_eq_of_pullback_metric
    (g s) (G s) U V Φ (hmetric s hsab) (fun z : V => K x t z.val s) y hspV.contMDiffAt
  rw [laplacian_restrictOpen (G s) V (fun z => K x t z s) hsp (Φ y)] at hlap
  have hrate := volumeRateWithin_core_eq g G hab hsab hG U V Φ hmetric y
  have hd := hK.adjoint s t hs hst ht x (Φ y).val
  simpa only [sliceLaplacian, ← hlap, ← hrate, Function.comp_def] using hd
end RicciFlow.Analysis.Heat.Evolving
