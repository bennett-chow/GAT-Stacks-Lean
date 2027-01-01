/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedNoncollapsedPresentation
import RicciFlow.Bamler.Entropy.NashDoubling
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound
import RicciFlow.Geometry.RicciFlowSolution

/-! # A pointed Nash floor at any prescribed earlier scale of a presentation -/
noncomputable section
open Set Filter MeasureTheory Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
universe u
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- For each fixed time at least one unit before the terminal pole, the
eventual scale-one floor in the definition of the presentation implies a
floor for the actual kernels at that time. A single additional unit of
backward flow gives the scalar bound needed for two-scale Nash comparison. -/
theorem ClosedNoncollapsedLimitPresentation.eventually_fixed_scale_nash_lower
    {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
    (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
    {s : ℝ} (hs : s ≤ h - 1) :
    ∃ B : ℝ, ∀ᶠ i in atTop,
      B ≤ pointedNashEntropy (P.metric i)
        (heatKernelOverOfLocallySmooth (P.metric i) ordConnected_Icc (P.ricciFlow i).locallySmooth)
        s h (P.pole i) := by
  let n : ℝ := Module.finrank ℝ E
  let R : ℝ := -n/2
  let τ := h-s
  let a := s-1
  have hτ : 1 ≤ τ := by dsimp only [τ]; linarith
  have has : a < s := by dsimp only [a]; linarith
  have hsh : s < h := by linarith
  have hah := has.trans hsh
  refine ⟨L - n/2 * Real.log (τ/1 * (1-(2*R/n)*(τ-1))),?_⟩
  have hdepth := (tendsto_natCast_atTop_atTop.comp P.depth_tendsto :
    Tendsto (fun i => (P.depth i : ℝ)) atTop atTop)
  filter_upwards [P.entropy,hdepth.eventually (eventually_gt_atTop (-a))] with i hN hi
  change -a < (P.depth i : ℝ) at hi
  let g := P.metric i
  let hg := P.ricciFlow i
  let K := heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth
  let D := RealTimeInterval.closed a h hah.le
  let S := toSolutionOn g D
  have hsub : Icc a h ⊆ (closedPoleSlab (P.depth i) h hh).carrier := by
    intro t ht
    exact ⟨by linarith [ht.1],ht.2⟩
  have hS : IsSolutionOn S := hg.isSolutionOn_closed hah hsub
  have ha := hsub (left_mem_Icc.mpr hah.le)
  have hh' := hsub (right_mem_Icc.mpr hah.le)
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth g ordConnected_Icc
    hg.locallySmooth (c := a) ha h hh' hah.le
  have hsc (y : N) : R ≤ S.scalar (h-τ) y := by
    have H := scalar_lower_bound_from_earlier_slice S hS has
      (Icc_subset_Icc le_rfl hsh.le) (Ioo_subset_Ioo le_rfl hsh.le) y
    rw [show h-τ = s by dsimp [τ]; ring]
    simpa only [R,n,show s-a = 1 by dsimp [a]; ring,mul_one] using H.le
  have H := pointedNashEntropy_two_scale S hS hK (hg.locallySmooth a ha h hh' hah.le) le_rfl
    (Subset.rfl : Ioo a h ⊆ D.regular) (Subset.rfl : Icc a h ⊆ D.carrier)
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))) zero_lt_one hτ
    (show τ ≤ h-a by dsimp [τ,a]; linarith) (P.pole i) hsc
  have hlower := (sub_le_sub_right hN _).trans H.2.1
  simpa only [show h-τ = s by dsimp [τ]; ring, n, SolutionOn.family_metric, S,
    toSolutionOn, g, hg] using hlower

end RicciFlow.VolumeDichotomy
