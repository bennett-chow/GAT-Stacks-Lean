import DifferentialGeometry.Analysis.Integration.RadialIntegralSmoothness

/-! # Linear maps and germs of radial integrals -/
noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace DifferentialGeometry.Integral
variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

private theorem radial_integrable (k : ℕ) {f : E → F} {U : Set E}
    (hstar : StarConvex ℝ 0 U) (hf : ContinuousOn f U) {x : E} (hx : x ∈ U) :
    IntervalIntegrable (fun t : ℝ => t ^ k • f (t • x)) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc zero_le_one
  apply (continuousOn_id.pow k).smul
  exact hf.comp (continuous_id.smul continuous_const).continuousOn
    (fun t ht => hstar.smul_mem hx ht.1 ht.2)

/-- Continuous linear maps commute with radial integration on a star-shaped
set on which the source is continuous. -/
theorem map_radialIntegral [CompleteSpace F] [CompleteSpace G]
    (L : F →L[ℝ] G) (k : ℕ) {f : E → F} {U : Set E}
    (hstar : StarConvex ℝ 0 U) (hf : ContinuousOn f U) {x : E} (hx : x ∈ U) :
    L (radialIntegral k f x) = radialIntegral k (fun y => L (f y)) x := by
  unfold radialIntegral
  rw [← L.intervalIntegral_comp_comm (radial_integrable k hstar hf hx)]
  simp only [_root_.map_smul]

/-- Finite sums commute with radial integration on a common star-shaped
continuity domain. -/
theorem radialIntegral_sum {ι : Type*} [Fintype ι] (k : ℕ) {f : ι → E → F} {U : Set E}
    (hstar : StarConvex ℝ 0 U) (hf : ∀ i, ContinuousOn (f i) U) {x : E} (hx : x ∈ U) :
    radialIntegral k (fun y => ∑ i, f i y) x = ∑ i, radialIntegral k (f i) x := by
  unfold radialIntegral
  simp only [Finset.smul_sum]
  exact intervalIntegral.integral_finsetSum
    (fun i _ => radial_integrable k hstar (hf i) hx)

/-- A radial integral depends only on the germ of its source at the center. -/
theorem radialIntegral_eventuallyEq (k : ℕ) {f h : E → F} (heq : f =ᶠ[𝓝 (0 : E)] h) :
    radialIntegral k f =ᶠ[𝓝 (0 : E)] radialIntegral k h := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp heq
  filter_upwards [Metric.ball_mem_nhds (0 : E) hr] with x hx
  unfold radialIntegral
  apply intervalIntegral.integral_congr
  intro t ht
  have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa only [uIcc_of_le zero_le_one] using ht
  have hs : t • x ∈ Metric.ball (0 : E) r :=
    (convex_ball (0 : E) r).starConvex (Metric.mem_ball_self hr) |>.smul_mem hx ht'.1 ht'.2
  change t ^ k • f (t • x) = t ^ k • h (t • x)
  rw [hb hs]

end DifferentialGeometry.Integral
