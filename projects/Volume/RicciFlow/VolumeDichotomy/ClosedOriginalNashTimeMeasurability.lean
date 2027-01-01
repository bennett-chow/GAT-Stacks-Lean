/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedSliceNashWindow
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Earlier-time monotonicity of the physical pointed Nash limit

The pole may move with the original closed row. Monotonicity on every
compact earlier-time interval gives Borel measurability of the full limit
as a function of the physical time.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy Bamler Bamler.MetricFlow
open scoped Manifold ContDiff Topology
universe u
namespace RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A pointwise limit on a fixed earlier band inherits time monotonicity
from the original ordinary heat kernels with their own physical poles. -/
theorem original_pointed_nash_limit_monotone_on_band
    (σ : ℕ → ℕ) (hσ : Tendsto σ atTop atTop) {a b : ℝ} (T : ℕ → ℝ) (x : ℕ → N)
    (age : ∀ᶠ i in atTop, b < T i ∧ T i ≤ h) (m : Icc a b → ℝ)
    (limit : ∀ s : Icc a b, Tendsto (fun i => pointedNashEntropy (P.metric (σ i))
      (heatKernelOverOfLocallySmooth (P.metric (σ i)) ordConnected_Icc
        (P.ricciFlow (σ i)).locallySmooth) s (T i) (x i)) atTop (𝓝 (m s))) :
    Monotone m ∧ Measurable m := by
  suffices mono : Monotone m from ⟨mono, mono.measurable⟩
  intro s t hst
  apply le_of_tendsto_of_tendsto (limit s) (limit t)
  have deep := ((tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (P.depth_tendsto.comp hσ)).eventually (eventually_ge_atTop (-a))
  filter_upwards [deep, age] with i hi pole
  let j := σ i
  let l := -((P.depth j : ℝ) + 1)
  have start : l ≤ a := by change -a ≤ (P.depth j : ℝ) at hi; dsimp [l]; linarith
  have lh : l < h := by dsimp [l]; linarith [Nat.cast_nonneg (α := ℝ) (P.depth j)]
  let S := toSolutionOn (P.metric j) (closedPoleSlab (P.depth j) h hh)
  have hS : IsSolutionOn S := (P.ricciFlow j).isSolutionOn_closed lh Subset.rfl
  have ker := forall_isEvolvingHeatKernel_heatKernelOverOfLocallySmooth (P.metric j)
    ordConnected_Icc (P.ricciFlow j).locallySmooth (c := l) (left_mem_Icc.mpr lh.le)
    h (right_mem_Icc.mpr lh.le) lh.le
  have mono := pointedNashEntropy_antitoneOn_scale S hS ker
    ((P.ricciFlow j).locallySmooth l (left_mem_Icc.mpr lh.le) h (right_mem_Icc.mpr lh.le) lh.le)
    pole.2 (Ioo_subset_Ioo le_rfl pole.2) (Icc_subset_Icc le_rfl pole.2)
    (Nat.pos_of_ne_zero (NeZero.ne (Module.finrank ℝ E))) (x i)
  have inBand (u : Icc a b) : T i - u.val ∈ Ioc (0 : ℝ) (T i - l) :=
    ⟨sub_pos.mpr (u.2.2.trans_lt pole.1), sub_le_sub_left (start.trans u.2.1) _⟩
  simpa only [sub_sub_cancel, SolutionOn.family_metric, S, toSolutionOn, j] using
    mono (inBand t) (inBand s) (sub_le_sub_left (show (s : ℝ) ≤ t from hst) _)

end RicciFlow.VolumeDichotomy.ClosedNoncollapsedLimitPresentation
