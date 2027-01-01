/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedPresentationPoleRows
import RicciFlow.VolumeDichotomy.ClosedSupportBallCover
import RicciFlow.Bamler.MetricFlow.SmoothFlowTransport
import RicciFlow.Bamler.Transport.KernelNeighborhoodBridge

/-! # Physical kernel balls on the original closed comparison rows -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Transport DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal ENNReal
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- The source before restricting to the support of the pole kernel. -/
abbrev originalFlow (n : ℕ) :=
  evolvingMetricFlowOfSuperRicciFlowOn ordConnected_Icc
    (metricFamilySmoothOn_of_forall_locallySmooth (P.ricciFlow n).locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric n) ordConnected_Icc
      (P.ricciFlow n).locallySmooth) ((P.ricciFlow n).isSuperRicciFlowOn.mono interior_subset)

/-- The exact smooth kernel defining the source pair. -/
abbrev originalKernel (n : ℕ) :=
  heatKernelOverOfLocallySmooth (P.metric n) ordConnected_Icc (P.ricciFlow n).locallySmooth

theorem originalKernel_on_slab (n : ℕ) :
    IsEvolvingHeatKernel (P.metric n) (-((P.depth n : ℝ)+1)) h (P.originalKernel n) := by
  have hab : -((P.depth n : ℝ)+1) ≤ h := by
    have := Nat.cast_nonneg (α := ℝ) (P.depth n)
    linarith
  exact forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric n) ordConnected_Icc
    (P.ricciFlow n).locallySmooth _ (left_mem_Icc.mpr hab) _ (right_mem_Icc.mpr hab) hab

/-- Spacetime coordinates on the original physical manifold, with the same time. -/
def originalCoordinates (n : ℕ) (w : (P.originalFlow n).SpaceTime) : N × ℝ :=
  (w.point, w.time)

/-- Native and physical P-star neighborhoods agree, including the terminal
Dirac row. No estimate or time change enters this equality. -/
theorem original_mem_kernelNeighborhood_iff (n : ℕ) (x y : (P.originalFlow n).SpaceTime)
    (A Tm Tp : ℝ≥0) (hb : (x.time : ℝ) - Tm ∈ (P.poleRows (some n)).times) :
    y ∈ (P.originalFlow n).parabolicNeighborhood x A Tm Tp hb ↔
      P.originalCoordinates n y ∈ kernelParabolicNeighborhood (P.originalKernel_on_slab n)
        (P.originalCoordinates n x) A Tm Tp := by
  let a : ℝ := -((P.depth n : ℝ)+1)
  let x' : SlabPoint N a h := (x.point, x.time)
  let y' : SlabPoint N a h := (y.point, y.time)
  have hab : a ≤ h := x.time.2.1.trans x.time.2.2
  have he := mem_parabolicNeighborhood_evolvingMetricFlowOfSuperRicciFlowOn_iff ordConnected_Icc
    (metricFamilySmoothOn_of_forall_locallySmooth (P.ricciFlow n).locallySmooth)
    (forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric n) ordConnected_Icc
      (P.ricciFlow n).locallySmooth) ((P.ricciFlow n).isSuperRicciFlowOn.mono interior_subset)
    hab (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) x' y' A Tm Tp hb.1
  apply he.trans
  exact (Set.ext_iff.mp (preimage_kernelParabolicNeighborhood_slab
    (P.originalKernel_on_slab n) x' A Tm Tp) y').symm

/-- A physical source ball is precisely its original metric-flow ball.
Centers are allowed outside the support at the terminal time. -/
theorem original_mem_starBall_iff (n : ℕ) (x y : (P.originalFlow n).SpaceTime) (r : ℝ≥0) :
    y ∈ (P.originalFlow n).starBall x r ↔ P.originalCoordinates n y ∈
      kernelParabolicBall (P.originalKernel_on_slab n) (P.originalCoordinates n x) r := by
  constructor
  · intro hy
    obtain ⟨hb, hm⟩ := mem_iUnion.mp hy
    exact (P.original_mem_kernelNeighborhood_iff n x y r (r^2) (r^2) hb).mp hm
  · intro hy
    have hb : (x.time : ℝ) - (r ^ 2 : ℝ≥0) ∈ (P.poleRows (some n)).times :=
      ⟨hy.choose, (sub_le_self _ (NNReal.coe_nonneg _)).trans x.time.2.2⟩
    exact mem_iUnion.mpr ⟨hb,
      (P.original_mem_kernelNeighborhood_iff n x y r (r^2) (r^2) hb).mpr hy⟩

/-- For points in the actual support, the same physical comparisons also
identify asymmetric neighborhoods with zero forward radius. -/
theorem supported_mem_kernelNeighborhood_iff (n : ℕ)
    (x y : (P.poleRows (some n)).flow.SpaceTime) (A Tm Tp : ℝ≥0)
    (hb : (x.time : ℝ) - Tm ∈ (P.poleRows (some n)).times) :
    y ∈ (P.poleRows (some n)).flow.parabolicNeighborhood x A Tm Tp hb ↔
      (y.point.val, (y.time : ℝ)) ∈ kernelParabolicNeighborhood (P.originalKernel_on_slab n)
        (x.point.val, (x.time : ℝ)) A Tm Tp := by
  let μ := (P.originalFlow n).conjugateHeatKernelOfGreatest (P.rowGreatest n) (P.pole n)
  exact (mem_parabolicNeighborhood_ofConjugateHeatFlowSupport_iff μ x y A Tm Tp hb).trans
    (P.original_mem_kernelNeighborhood_iff n (supportCoverPoint μ x) (supportCoverPoint μ y)
      A Tm Tp hb)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
