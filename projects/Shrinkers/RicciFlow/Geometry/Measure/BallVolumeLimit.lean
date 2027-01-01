/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Distance.BallCenterComparison
import RicciFlow.Analysis.Calculus.PowerProfileScaling
import Mathlib.MeasureTheory.Measure.Real

/-! # Basepoint independence of actual ball-volume limits

The measure is arbitrary and need only be finite on balls at one center.
No Ricci-curvature sign or volume-comparison monotonicity is used.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold
open scoped Topology ContDiff Manifold

namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [PreconnectedSpace M]

/-- An actual power-law ball-volume limit is independent of the center.
Finiteness is assumed at the first center and proved at the second before
using real-valued measure monotonicity. -/
theorem tendsto_riemannianBallOf_measure_real_div_pow_of_center
    [MeasurableSpace M] (g : SmoothRiemannianMetric I M) (μ : Measure M)
    (o p : M) (m : ℕ) {L : ℝ}
    (hfinite : ∀ r : ℝ, μ (riemannianBallOf g o r) ≠ ⊤)
    (hlim : Tendsto (fun r => μ.real (riemannianBallOf g o r) / r ^ m) atTop (𝓝 L)) :
    Tendsto (fun r => μ.real (riemannianBallOf g p r) / r ^ m) atTop (𝓝 L) := by
  let D := (riemannianEDistOf g o p).toReal
  have hlo := RicciFlow.Analysis.tendsto_power_profile_add m hlim (-D)
  have hhi := RicciFlow.Analysis.tendsto_power_profile_add m hlim D
  have hb : ∀ᶠ r : ℝ in atTop,
      μ.real (riemannianBallOf g o (r + -D)) / r ^ m ≤
          μ.real (riemannianBallOf g p r) / r ^ m ∧
        μ.real (riemannianBallOf g p r) / r ^ m ≤
          μ.real (riemannianBallOf g o (r + D)) / r ^ m := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hupper := riemannianBallOf_subset_add_distance g p o r
    have hlower : riemannianBallOf g o (r + -D) ⊆ riemannianBallOf g p r := by
      have h := riemannianBallOf_subset_add_distance g o p (r + -D)
      simpa only [riemannianEDistOf_comm g p o, D, neg_add_cancel_right] using h
    have hpf := measure_ne_top_of_subset hupper (hfinite (r + D))
    exact ⟨div_le_div_of_nonneg_right (measureReal_mono hlower hpf) (by positivity),
      div_le_div_of_nonneg_right (measureReal_mono hupper (hfinite (r + D))) (by positivity)⟩
  exact hlo.squeeze' hhi (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)

end DifferentialGeometry
