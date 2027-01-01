/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedOriginalPointNashUniform
import RicciFlow.VolumeDichotomy.Closing.SplittingTrajectoryRegularNashFloor
import RicciFlow.Geometry.Flow.RicciFlow.ScalarLowerBound

/-! # A uniform negative potential floor on the actual convergent original rows

The same source family is retained. The constant is chosen before every
late source row, every positive backward age at most one half, and every
earlier spatial point. Scalar history and the proved uniform-age original
Nash floor supply the estimate; no potential floor is an input.
-/
noncomputable section
open Set Filter Topology Manifold DifferentialGeometry MeasureTheory
open Bamler Bamler.MetricFlow Bamler.SmoothFlow
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow RicciFlow.Geometry RicciFlow.Bamler.HeatKernelBootstrap
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Geometry.Flow
open scoped Manifold ContDiff NNReal ENNReal Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {N : Type u} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [T2Space N] [CompactSpace N] [ConnectedSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩

/-- One dimensionless lower bound for the actual original kernel potentials
at all sufficiently late rows and all shrinking positive ages. -/
theorem eventually_original_convergent_row_potential_floor
    (full : Q.times = Iic h)
    (conc : Q.flow.IsHConcentrated (bamlerHn (Module.finrank ℝ E)))
    (pole : Q.HasSingletonSlice h) (X : ∀ o, (P.poleRows o).flow.SpaceTime)
    (hX : P.comparison.PointConvergesWithin
      (fun o => (X o).time) (fun o => (X o).point) ∅)
    (past : ((X none).time : ℝ) < h) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ k in atTop, ∀ ρ ∈ Ioc (0 : ℝ) (1 / 2), ∀ w : N,
      -C ≤ kernelPotential (P.metric k)
        (heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
          (P.ricciFlow k).locallySmooth)
        ((X (some k)).time - ρ ^ 2) (X (some k)).time (X (some k)).point.val w := by
  obtain ⟨Y, _, hN⟩ := P.exists_original_convergent_row_small_age_nash_floor
    full conc pole X hX past
  let n : ℝ := Module.finrank ℝ E
  let κ : ℝ := n + 1
  let C := Closing.regularNashPotentialFloor (Module.finrank ℝ E) Y κ
  have hn : 0 < Module.finrank ℝ E := Nat.pos_of_ne_zero (NeZero.ne _)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hκ : 0 ≤ κ := by dsimp [κ]; linarith
  refine ⟨C, le_max_left _ _, ?_⟩
  let T : ℝ := (X none).time
  let a₀ : ℝ := T - 3
  have htime : Tendsto (fun k : ℕ => ((X (some k)).time : ℝ)) atTop (𝓝 T) :=
    ((P.comparison.pointConvergesWithin_iff _ _ _).mp hX).1
  have hwindow := htime.eventually (Ioo_mem_nhds (by dsimp [T]; linarith)
    (by dsimp [T]; linarith) : Ioo (T - 1) (T + 1) ∈ 𝓝 T)
  have hdepth : Tendsto (fun k => (P.depth k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp P.depth_tendsto
  filter_upwards [hN, hwindow, hdepth.eventually (eventually_ge_atTop (-a₀))]
    with k hNk hw hd
  intro ρ hρ w
  let Tk : ℝ := (X (some k)).time
  let s : ℝ := Tk - ρ ^ 2
  let a : ℝ := -((P.depth k : ℝ) + 1)
  have haa : a ≤ a₀ := by dsimp [a]; linarith
  have hρsq : ρ ^ 2 ≤ (1 / 4 : ℝ) := by
    have h := pow_le_pow_left₀ hρ.1.le hρ.2 2
    norm_num at h ⊢
    exact h
  have hah : a < h := by
    dsimp [a]
    have := Nat.cast_nonneg (α := ℝ) (P.depth k)
    linarith
  let S := toSolutionOn (P.metric k) (closedPoleSlab (P.depth k) h hh)
  have hS : IsSolutionOn S := isSolutionOn_closed_of_isRicciFlowOn hah (P.ricciFlow k)
  have ha : a ∈ (closedPoleSlab (P.depth k) h hh).carrier := left_mem_Icc.mpr hah.le
  have ht : h ∈ (closedPoleSlab (P.depth k) h hh).carrier := right_mem_Icc.mpr hah.le
  let K := heatKernelOverOfLocallySmooth (P.metric k) ordConnected_Icc
    (P.ricciFlow k).locallySmooth
  have hK := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth
    (P.metric k) ordConnected_Icc (P.ricciFlow k).locallySmooth a ha h ht hah.le
  have hgap : 1 ≤ s - a₀ := by dsimp [s, Tk, a₀]; linarith [hw.1]
  have hstart : a ≤ s := by linarith
  have hbefore : s < Tk := by dsimp [s]; nlinarith [sq_pos_of_pos hρ.1]
  have hTk : Tk ≤ h := (X (some k)).time.2.2
  have hscal (v : N) : -n / 2 ≤ metricScalarAt (P.metric k s) v := by
    have hs := scalar_lower_bound_from_earlier_slice S hS
      (show a₀ < s by linarith)
      (show Icc a₀ s ⊆ (closedPoleSlab (P.depth k) h hh).carrier from
        fun _ hx => ⟨haa.trans hx.1, hx.2.trans (hbefore.le.trans hTk)⟩)
      (show Ioo a₀ s ⊆ (closedPoleSlab (P.depth k) h hh).regular from
        fun _ hx => ⟨haa.trans_lt hx.1, hx.2.trans_le (hbefore.le.trans hTk)⟩) v
    have hquot : -n / 2 ≤ -n / (2 * (s - a₀)) := by
      apply (le_div_iff₀ (by linarith)).mpr
      have hmul := mul_le_mul_of_nonneg_left hgap hn0
      nlinarith
    exact hquot.trans (by
      simpa [S, toSolutionOn, SolutionOn.scalar, SolutionFamily.scalar, n] using hs.le)
  have hdef : -(-n / 2) * (Tk - s) ≤ κ := by
    have hmul := mul_le_mul_of_nonneg_left hρsq hn0
    dsimp [s, κ]
    nlinarith
  exact kernelPotential_ge_neg_entropy_bound S hS hK
    ((P.ricciFlow k).locallySmooth a ha h ht hah.le)
    (Subset.rfl : Ioo a h ⊆ (closedPoleSlab (P.depth k) h hh).regular)
    (Subset.rfl : Icc a h ⊆ (closedPoleSlab (P.depth k) h hh).carrier)
    hstart hbefore hTk hn (-n / 2) hscal κ hκ hdef (X (some k)).point.val
    (hNk ρ hρ) w

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
