/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.Bamler.Structure.CurvatureRadiusCompactnessLimitLowerVolume
import RicciFlow.Bamler.MetricFlow.ConvergenceChartRegularClauses

/-! # Uniform limit-ball volume from individual actual source chart stages

The ordinary source chart volume is converted to the native regular slice
volume before using the pinned parabolic-stage transfer. The numerical floor
is independent of the chosen stage and its subsequence. In particular, this
lemma can be applied separately at every limit center; no common good source
subsequence is asserted.
-/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Geometry Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped Manifold ContDiff ENNReal NNReal Topology
namespace RicciFlow.VolumeDichotomy
universe u v
variable {I : Option ℕ → Set ℝ} {P : ∀ o, MetricFlowPair.{u} (I o)}
  (hI : ∀ o, (P o).times.OrdConnected) (hIn : ∀ o, (P o).times.Nontrivial)
  (hcompat : RegularPartsCompatible P)


variable {A J : Set ℝ}
  {C : Correspondence.{u, v} (fun o => (P o).flow) A}
  {xs : ∀ k, (P (some k)).flow.SpaceTime} {D Tm Tp a b r : ℝ}

/-- A source chart at scale ρ/4 has its lower-volume ball at exactly ρ/8,
the source radius required by the pinned stage transfer. The loss 2^⌊H/4⌋
depends on the common concentration constant, not on an individual stage.
The target neighborhood and its actual selected smooth locus remain explicit. -/
theorem stage_regularBallVolume_ge_of_source_chart_bounds {H : ℝ≥0}
    (setting : Setting P C J H) (α : ℝ) (positiveVolume : 0 < α)
    (St : ParabolicStage hI hIn hcompat xs D Tm Tp a b r)
    {x : (P none).flow.SpaceTime}
    (converges : C.PointConvergesWithin (fun o => (extend x xs o).time)
      (fun o => (extend x xs o).point) J)
    (regular : x ∈ (P none).flow.regularPart) {ρ T₁m T₁p : ℝ}
    (positiveRadius : 0 < ρ) (stageRadius : ρ < r)
    (positivePast : 0 < T₁m) (positiveFuture : 0 < T₁p)
    (pastStage : a ≤ -T₁m) (futureStage : T₁p ≤ b)
    (pastTime : ∃ s ∈ I none, s ≤ (x.time : ℝ) - T₁m)
    (futureTime : ∃ s ∈ I none, (x.time : ℝ) + T₁p ≤ s)
    (unscathed : (regularSpacetime hI hIn hcompat none).IsOpenUnscathed
      ⟨x, regular⟩ ρ T₁m T₁p)
    (smooth : Subtype.val '' (regularSpacetime hI hIn hcompat none).openParabolicNbhd
      ⟨x, regular⟩ ρ T₁m T₁p ⊆ smoothSet C J hI hIn hcompat)
    (sourceBounds : ∀ᶠ k in atTop,
      ∃ (ψ : (P (some (St.sub k))).flow.RegularChart) (y : ψ.Carrier)
        (ht : ((xs (St.sub k)).time : ℝ) ∈ ψ.openTimes),
        ψ.toSpaceTime (y, ⟨_, ht.1⟩) = xs (St.sub k) ∧
        (ψ.toChartFlow y (xs (St.sub k)).time).Bounds (ρ / 4) α) :
    0 < α / (2 : ℝ) ^ ⌊(H : ℝ) / 4⌋₊ ∧
      ENNReal.ofReal (α / (2 : ℝ) ^ ⌊(H : ℝ) / 4⌋₊) ≤
        regularBallVolume hI hIn hcompat none x ρ := by
  apply St.le_regularBallVolume_uniform_of_eventually_lower setting converges regular
    positiveRadius stageRadius positivePast positiveFuture pastStage futureStage
    pastTime futureTime unscathed smooth ?_ positiveVolume
  filter_upwards [sourceBounds] with k hk
  obtain ⟨ψ, y, ht, point, bounds⟩ := hk
  have floor := bounds.volume.trans
    (volume_ball_le_regularBallVolume hI hIn hcompat ψ y ht ((ρ / 4) / 2))
  rw [point] at floor
  simpa only [div_div, show (4 : ℝ) * 2 = 8 by norm_num] using floor

end RicciFlow.VolumeDichotomy
