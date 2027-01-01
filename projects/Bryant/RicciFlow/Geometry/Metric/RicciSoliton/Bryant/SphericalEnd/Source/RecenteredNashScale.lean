/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.RecenteredRoundEntropy

/-! # The entropy floor in the actual first-rescaled Ricci metrics -/
noncomputable section
open Set Filter MeasureTheory Topology Bamler Manifold DifferentialGeometry
open Bamler.MetricFlow Bamler.MetricFlowPair
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Bamler.Entropy
open scoped ENNReal NNReal Topology Manifold
universe u
namespace BryantBlueprint.FirstScaleNashProfile
attribute [local instance] ClosedFlowSource.topology ClosedFlowSource.charts
  ClosedFlowSource.manifold ClosedFlowSource.hausdorff ClosedFlowSource.compact
variable {S : ClosedFlowSource.{u}} {P : MetricFlowPair.{u} (Iio (0 : ℝ))}
    {s : P.times} {q : P.flow.Slice s}
    {t : ℕ → Ico 0 S.endTime} {p : ∀ n, S.flow.Slice (t n)} {l : ℕ → ℝ≥0}
    [∀ n, NeZero (l n)] {W : ℝ} (A : FirstScaleNashProfile S P s q t p l W)

/-- The physical time of the original closed flow corresponding to the fixed first-zoom pole. -/
abbrev terminal (n : ℕ) : Ico 0 S.endTime :=
  S.flow.pointedPhysicalTime (t (A.index n)) (p (A.index n)) (l (A.index n)) ⟨s,A.actual n⟩

/-- The physical spatial pole in the actual closed smooth manifold. -/
abbrev sourcePoint (n : ℕ) : S.Space :=
  (S.coords (A.terminal n)).symm (S.flow.pointedPhysicalPoint (t (A.index n)) (p (A.index n))
    (l (A.index n)) ⟨s,A.actual n⟩ (A.center n))

/-- An unclipped, fixed positive waiting time in the actual parabolically rescaled
metric and kernel of the first zoom. The moving spatial pole is the physical point
in the first-scale approximation of the chosen stationary point. -/
theorem eventually_rescaled_nash_lower {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      let c := (l (A.index n) : ℝ)^2
      let g := rescaledMetricFamily S.solution.family.metric c
        MetricFlow.sq_scale_pos (A.terminal n)
      let K := rescaledKernel (Module.finrank ℝ (Euc 4)) (A.kernel n) c (A.terminal n)
      W - ε < pointedNashEntropy g K (-r) 0 (A.sourcePoint n) := by
  filter_upwards [A.lower r hr ε hε,A.depth.eventually_ge_atTop r] with n hN hdeep
  let b := A.terminal n
  let c := (l (A.index n) : ℝ)^2
  have hc : 0 < c := sq_scale_pos
  have hlag : r / c ≤ (b:ℝ) / 2 := (div_le_iff₀ hc).mpr (by
    simpa only [mul_comm] using hdeep)
  change W - ε < pointedNashEntropy S.solution.family.metric (A.kernel n)
    ((b:ℝ) - min ((b:ℝ)/2) (r/c)) b (A.sourcePoint n) at hN
  rw [min_eq_right hlag] at hN
  have has : (S.halfTime b : ℝ) ≤ (b:ℝ) - r/c := by
    change (b:ℝ)/2 ≤ _
    linarith only [hlag]
  have hh := pointedNashEntropy_parabolic_rescale (A.original n) has
    (sub_lt_self _ (div_pos hr hc)) le_rfl c hc b (A.sourcePoint n)
  have ht : c * (((b:ℝ) - r/c) - b) = -r := by field_simp; ring
  simp only [ht,sub_self,mul_zero] at hh
  exact hN.trans_eq hh.symm

end BryantBlueprint.FirstScaleNashProfile
