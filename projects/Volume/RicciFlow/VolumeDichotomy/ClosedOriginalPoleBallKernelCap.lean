/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectorySourceKernelCap
import RicciFlow.VolumeDichotomy.ClosedPresentationSmoothBalls

/-! # One original density bound throughout a spatial ball of later poles -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow Bamler.MetricFlowPair Bamler.SmoothFlow
open DifferentialGeometry RicciFlow.Geometry
open scoped Manifold ContDiff Topology ENNReal NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- A fixed-time metric ball about a point in the terminal parabolic ball fits
in the enlarged terminal parabolic ball. All base times are explicit. -/
theorem closedFlow_spatial_ball_in_larger_terminal_ball {I : Set ℝ} (F : MetricFlow.{u} I)
    (p x : F.SpaceTime) (A R : ℝ≥0) (hp : (p.time : ℝ) - (A ^ 2 : ℝ≥0) ∈ I)
    (hx : (x.time : ℝ) - (R ^ 2 : ℝ≥0) ∈ I) (hbig : (p.time : ℝ) - ((R + A) ^ 2 : ℝ≥0) ∈ I)
    (inside : x ∈ F.parabolicBall p A hp) (y : F.Slice x.time) (close : edist x.point y < R) :
    (⟨x.time,y⟩ : F.SpaceTime) ∈ F.parabolicBall p (R + A) hbig := by
  apply F.parabolicBall_subset_of_mem x p R A hx hp hbig inside
  have before : (⟨(x.time : ℝ) - (R ^ 2 : ℝ≥0),hx⟩ : I) ≤ x.time :=
    sub_le_self _ (R ^ 2).coe_nonneg
  exact ⟨before,le_add_of_nonneg_right (R ^ 2).coe_nonneg,
    (F.wassersteinOnePrimal_kernel_le_edist _ _ before x.point y).trans_lt close⟩

namespace ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

private theorem exists_physical_supported_slice_point (k : ℕ)
    (t : (P.poleRows (some k)).times) (ht : (t : ℝ) < h) (w : N) :
    ∃ y : (P.poleRows (some k)).flow.Slice t, y.val = w := by
  let F := P.originalFlow k
  let μ := F.conjugateHeatKernelOfGreatest (P.rowGreatest k) (P.pole k)
  have supp := ConjugateHeatFlow.support_eq_sliceSupport F μ t ⟨h,(P.rowGreatest k).1⟩ ht
  have all : F.sliceSupport t = univ :=
    sliceSupport_evolvingMetricFlowOfSuperRicciFlowOn_eq_univ ordConnected_Icc _ _ _
      (t := ⟨h,(P.rowGreatest k).1⟩) ht
  exact ⟨⟨w,(supp.trans all).ge (mem_univ (show F.Slice t from w))⟩,rfl⟩

/-- The original closed-kernel bound holds simultaneously for all physical
poles in a later spatial ball. Its constant precedes the row, the center,
the physical test point, the earlier spatial point and the heat radius. -/
theorem eventually_original_spatial_ball_kernel_cap (hdim : Module.finrank ℝ E = 4)
    (A R : ℝ≥0) (hA : 1 ≤ A) {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop,
      ∀ (x : (P.poleRows (some k)).flow.SpaceTime) (_ : (x.time : ℝ) < h)
        (hp : h - (A ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times),
        x ∈ (P.poleRows (some k)).flow.parabolicBall (P.terminalRow k) A hp →
        ∀ (w : N), riemannianEDistOf (P.metric k x.time) x.point.val w < R →
        ∀ ρ ∈ Icc α (((R + A : ℝ≥0) : ℝ)/2), ∀ v : N,
          P.originalKernel k w x.time v (x.time - ρ ^ 2) ≤ C := by
  have big : 1 ≤ R + A := hA.trans (le_add_of_nonneg_left (bot_le : (0 : ℝ≥0) ≤ R))
  obtain ⟨C,hC,cap⟩ := P.eventually_original_terminal_ball_kernel_cap hdim big hα
  have depth : Tendsto (fun i => (P.depth i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  refine ⟨C,hC,?_⟩
  filter_upwards [cap,depth.eventually (eventually_ge_atTop ((A : ℝ) ^ 2 + (R : ℝ) ^ 2 - h))]
    with k kernel deep
  obtain ⟨hb, bound⟩ := kernel
  intro x past hp inside w near ρ lag v
  obtain ⟨y,hy⟩ := P.exists_physical_supported_slice_point k x.time past w
  have low : h - (A ^ 2 : ℝ≥0) ≤ (x.time : ℝ) := inside.1
  have hx : (x.time : ℝ) - (R ^ 2 : ℝ≥0) ∈ (P.poleRows (some k)).times := by
    change -((P.depth k : ℝ) + 1) ≤ _ ∧ _ ≤ h
    rw [NNReal.coe_pow] at low ⊢
    exact ⟨by linarith, (sub_le_self _ (sq_nonneg _)).trans past.le⟩
  have dist : edist x.point y < R := by
    change riemannianEDistOf (P.metric k x.time) x.point.val y.val < _
    rwa [hy]
  have incl := closedFlow_spatial_ball_in_larger_terminal_ball (P.poleRows (some k)).flow
    (P.terminalRow k) x A R hp hx hb inside y dist
  have val := bound ⟨x.time,y⟩ incl ρ lag v
  change P.originalKernel k y.val x.time v (x.time - ρ ^ 2) ≤ C at val
  rwa [hy] at val

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
