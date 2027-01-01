/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedModelScalarBallSource

/-! # A single pointed entropy floor at every closed-source curvature-moment scale -/
noncomputable section
open Set Filter MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.SmoothKernel
open RicciFlow.Bamler.Entropy RicciFlow.Bamler.Volume
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {N : Type*} [TopologicalSpace N] [ChartedSpace E N] [IsManifold 𝓘(ℝ, E) ∞ N]
  [SigmaCompactSpace N] [T2Space N] [ConnectedSpace N]
private local instance : MeasurableSpace N := borel N
private local instance : BorelSpace N := ⟨rfl⟩
namespace ClosedBlowupSource

/-- For every fixed comparison scale R, all late rows admit the complete history
of length 2 R²/λ. The pointed Nash lower bound is uniform before choosing R or its
center and uses the same genuine kernel as the closed-source Bamler estimate. -/
theorem eventual_backward_moving_ball_entropy (B : ClosedBlowupSource (E := E) (N := N)) :
    let _ : CompactSpace N := ⟨B.closed⟩
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop,
      let r := R / Real.sqrt (B.scale i)
      0 < r ∧ Icc (B.time i - 2*r^2) (B.time i) ⊆ Ioo 0 B.T ∧
      ∀ x : N, -Y ≤ pointedNashEntropy B.flow.family.metric B.interiorKernel
        (B.time i - r^2) (B.time i) x := by
  let _ : CompactSpace N := ⟨B.closed⟩
  have ha : B.T/2 ∈ Ioo 0 B.T := ⟨by linarith [B.T_pos],by linarith [B.T_pos]⟩
  obtain ⟨c,hc⟩ := B.interiorKernel_nash_lower ha
  refine ⟨max 0 (-c),le_max_left _ _,?_⟩
  intro R hR
  filter_upwards [B.eventually_scalar_ball_past ha.2 0 (2*R^2)] with i hi
  let r := R / Real.sqrt (B.scale i)
  have hr : 0 < r := div_pos hR (Real.sqrt_pos.mpr (B.scale_pos i))
  have hr2 : r^2 = R^2 / B.scale i := by
    dsimp only [r]
    rw [div_pow,Real.sq_sqrt (B.scale_pos i).le]
  have hearly : B.T / 2 ≤ B.time i - 2*r^2 := by
    simpa only [hr2,zero_div,add_zero,mul_div_assoc] using hi
  have hT := (B.time_mem i).2
  refine ⟨hr,fun s hs => ⟨ha.1.trans_le (hearly.trans hs.1),hs.2.trans_lt hT⟩,?_⟩
  intro x
  have hlow := hc (B.time i-r^2) (B.time i) (by linarith [sq_nonneg r])
    (by nlinarith [sq_pos_of_pos hr]) hT x
  exact (by linarith only [le_max_right (0:ℝ) (-c)] : -max 0 (-c) ≤ c).trans hlow

end ClosedBlowupSource
end RicciFlow.VolumeDichotomy
