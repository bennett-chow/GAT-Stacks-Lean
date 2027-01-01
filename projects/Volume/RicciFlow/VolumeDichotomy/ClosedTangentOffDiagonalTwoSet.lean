/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Analysis.Heat.Evolving.TwoSetConcentration
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls

/-! # Actual closed-row two-set heat-kernel concentration

The same original kernel and physical earlier metric are retained. The required
super-Ricci inequality is derived from the genuine Ricci-flow equation. This is
the two-set input in Bamler I, arXiv v3, proof of `Lem_Gaussian_estimate`.
-/
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
section General
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Literal two-set concentration for an actual closed Ricci flow's supplied
kernel. No super-Ricci or concentration estimate is assumed independently. -/
theorem closedRicciKernel_two_set_concentration
    {g : ℝ → SmoothRiemannianMetric I M} {a b s t : ℝ}
    (hflow : RicciFlow.Geometry.IsRicciFlowOn g (Icc a b))
    {K : KernelFunction M} (hK : IsEvolvingHeatKernel g a b K)
    (has : a ≤ s) (hst : s < t) (htb : t ≤ b) (x : M) (A B : Set M)
    (hB : MeasurableSet B) :
    (conjugateKernelMeasure g K t x s).real A *
      (conjugateKernelMeasure g K t x s).real B ≤
        Real.exp (-(riemannianSetDist (g s) A B)^2 / (8 * (t - s))) := by
  have hab : a ≤ b := has.trans (hst.le.trans htb)
  have hg := hflow.locallySmooth a ⟨le_rfl, hab⟩ b ⟨hab, le_rfl⟩ hab
  apply conjugateKernel_two_set_concentration hK hg has hst htb _ x A B hB
  intro r hr y V
  have inner : r ∈ Ioo a b := ⟨has.trans_lt hr.1, hr.2.trans_le htb⟩
  exact ((hflow.equation r (Ioo_subset_Icc_self inner) y V V).hasDerivAt
    (Icc_mem_nhds inner.1 inner.2)).deriv.ge
end General

open _root_.Bamler _root_.Bamler.MetricFlow _root_.Bamler.MetricFlowPair
  _root_.Bamler.SmoothFlow
open RicciFlow.Analysis.Heat.SmoothKernel
attribute [local instance] borelOf
universe u
namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- Every original row has the two-set estimate at every admissible physical
pole and earlier time. No subsequence, replacement kernel or limit law is used. -/
theorem original_two_set_concentration (n : ℕ) {s t : ℝ}
    (has : -((P.depth n : ℝ) + 1) ≤ s) (hst : s < t) (ht : t ≤ h)
    (x : N) (A B : Set N) (hB : MeasurableSet B) :
    (conjugateKernelMeasure (P.metric n) (P.originalKernel n) t x s).real A *
      (conjugateKernelMeasure (P.metric n) (P.originalKernel n) t x s).real B ≤
        Real.exp (-(riemannianSetDist (P.metric n s) A B)^2 / (8 * (t - s))) := by
  exact closedRicciKernel_two_set_concentration (P.ricciFlow n)
    (P.originalKernel_on_slab n) has hst ht x A B hB

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
