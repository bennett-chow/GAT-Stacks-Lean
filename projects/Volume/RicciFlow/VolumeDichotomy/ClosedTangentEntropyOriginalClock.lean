/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedTangentScalarSelfsimilarityAnchors
import RicciFlow.VolumeDichotomy.TangentClosedRescaling
import Mathlib.Topology.Order.AtTopBotIxx

/-! # The exact source scale and earlier time in a tangent-row entropy comparison -/
noncomputable section
open Set Filter DifferentialGeometry Bamler Bamler.MetricFlow
open RicciFlow.Geometry RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open scoped Manifold ContDiff Topology NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- The earlier time of a unit-age observation on any sequence of actual zooms approaches
the pole from its strict past. -/
theorem tangent_unit_clock_tendsto_zero_age {b : ℝ} (c : ℕ → ℝ) (pos : ∀ i, 0 < c i)
    (large : Tendsto c atTop atTop) :
    Tendsto (fun i => (⟨b - 1 / (c i) ^ 2,
      sub_lt_self b (one_div_pos.mpr (sq_pos_of_pos (pos i)))⟩ : Iio b)) atTop atTop := by
  rw [tendsto_Iio_atTop]
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,.of_forall fun i => sub_lt_self b (one_div_pos.mpr (sq_pos_of_pos (pos i)))⟩
  have vanish := (tendsto_inv_atTop_zero.comp large).pow 2
  simpa only [Function.comp_apply,one_div,inv_pow,zero_pow (by decide : 2 ≠ 0),sub_zero] using
    (tendsto_const_nhds (x := b)).sub vanish

namespace ClosedNoncollapsedLimitPresentation
attribute [local instance] borelOf
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)] {N : Type u} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space N] [ConnectedSpace N] [CompactSpace N]
  {h L : ℝ} {hh : 0 ≤ h} {Q : MetricFlowPair.{u} (Iic h)}
  (P : ClosedNoncollapsedLimitPresentation (E := E) (N := N) hh L Q)

/-- A zoom row taken from the original closed flow has exactly its physical original
entropy at age one over scale squared. This also includes rows of depth zero. -/
theorem unitNashAnchor_eq_original_on_rescaled_row
    {T : MetricFlowPair.{u} (Iic (0 : ℝ))} {Y : ℝ}
    (S : ClosedNoncollapsedLimitPresentation (E := E) (N := N) (le_refl 0) Y T)
    (i j : ℕ) (b c : ℝ) (hc : 0 < c) (x : N)
    (clock : MapsTo (fun t : ℝ => b + t / c ^ 2) (closedPoleSlab (S.depth j) 0 (le_refl 0)).carrier
      (closedPoleSlab (P.depth i) h hh).carrier)
    (metric : S.metric j = rescaledMetricFamily (P.metric i) (c ^ 2) (sq_pos_of_pos hc) b)
    (pole : S.pole j = x) :
    S.unitNashAnchor j = pointedNashEntropy (P.metric i)
      (heatKernelOverOfLocallySmooth _ ordConnected_Icc (P.ricciFlow i).locallySmooth)
      (b - 1 / c ^ 2) b x := by
  have start : (-1 : ℝ) ∈ (closedPoleSlab (S.depth j) 0 (le_refl 0)).carrier := by
    change -((S.depth j : ℝ) + 1) ≤ -1 ∧ -1 ≤ 0
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (S.depth j)]
  have finish : (0 : ℝ) ∈ (closedPoleSlab (S.depth j) 0 (le_refl 0)).carrier :=
    right_mem_Icc.mpr (by linarith [Nat.cast_nonneg (α := ℝ) (S.depth j)])
  have law := closed_rescaled_kernel_nash_eq (P.metric i) (P.ricciFlow i) (c ^ 2)
    (sq_pos_of_pos hc) b (S.depth j) clock start finish (by norm_num) x
  let G := rescaledMetricFamily (P.metric i) (c ^ 2) (sq_pos_of_pos hc) b
  let hG := closed_rescaled_ricciFlowOn (P.metric i) (P.ricciFlow i) (c ^ 2)
    (sq_pos_of_pos hc) b (S.depth j) clock
  have transport (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) N)
      (hg : IsRicciFlowOn g (closedPoleSlab (S.depth j) 0 (le_refl 0)).carrier) (eq : g = G) :
      pointedNashEntropy g (heatKernelOverOfLocallySmooth g ordConnected_Icc hg.locallySmooth)
        (-1) 0 x = pointedNashEntropy G
          (heatKernelOverOfLocallySmooth G ordConnected_Icc hG.locallySmooth) (-1) 0 x := by
    subst g
    rfl
  unfold unitNashAnchor
  rw [pole]
  apply (transport _ (S.ricciFlow j) metric).trans
  simpa only [zero_div,add_zero,neg_div,sub_eq_add_neg] using law

end ClosedNoncollapsedLimitPresentation
end RicciFlow.VolumeDichotomy
