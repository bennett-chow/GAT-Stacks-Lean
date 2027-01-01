import RicciFlow.CheegerNaber2015.FourManifold.OrbifoldMetric.LocalBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Integral
import Mathlib.Analysis.Calculus.FDeriv.Measurable

/-! Subcritical integrability of the actual lifted metric derivatives up to the vertex. -/
noncomputable section
open Set Manifold Metric Filter Function MeasureTheory
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry HarmonicRadius Metric.SplitCone
local notation "V" => EuclideanSpace ℝ (Fin 4)
local notation "J" => ModelWithCorners.prod 𝓘(ℝ) (𝓡 3)
variable {M : ℕ → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] {Q : RoundSphereQuotient V 3}
    {g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)} {p : ∀ i, M i} {a : ℕ → ℝ} {b ε : ℝ}
    {P : ∀ i, PartialDiffeomorph J (𝓡 4) (positiveRadius × Q.Q) (M i) ∞}
    {G : V → MetricCoefficients 4} {U : Ultrafilter ℕ}
    (H : ∀ i, IsInwardQuotientChart (g i) (p i) Q (a i) b ε (P i))
    (ha : Tendsto a atTop (𝓝 0)) (L : IsInwardCoefficientLimit g P U b G)
    (hU : (U : Filter ℕ) ≤ atTop) (hε : 0 ≤ ε)
include H ha L hU hε

theorem IsInwardCoefficientLimit.norm_fderiv_le {x : V} (hx : x ≠ 0) (hb : ‖x‖ < b) :
    ‖fderiv ℝ G x‖ ≤ 2 * ε / ‖x‖ := by
  let r := min ‖x‖ (b-‖x‖) / 2
  have hn := norm_pos_iff.mpr hx
  have hr : 0 < r := half_pos (lt_min hn (sub_pos.mpr hb))
  have hhalf : r ≤ ‖x‖/2 := by
    dsimp [r]
    linarith [min_le_left ‖x‖ (b-‖x‖)]
  have hrx : r < ‖x‖ := by linarith
  have hrb : ‖x‖ + r < b := by
    dsimp [r]
    linarith [min_le_right ‖x‖ (b-‖x‖)]
  have hLip := L.lipschitzOn_closedBall H ha hU hrx hrb
  have hh := norm_fderiv_le_of_lipschitzOn ℝ (closedBall_mem_nhds x hr) hLip
  rw [Real.coe_toNNReal _ (div_nonneg hε (sub_pos.mpr hrx).le)] at hh
  refine hh.trans ((div_le_div_iff₀ (sub_pos.mpr hrx) hn).mpr ?_)
  nlinarith only [mul_le_mul_of_nonneg_left hhalf hε]

/-- The norm of the classical derivative of the limiting Cartesian coefficients has finite
p-th integral across the vertex for every positive p less than four. -/
theorem IsInwardCoefficientLimit.integrableOn_norm_fderiv_rpow {q : ℝ} (hq : 0 < q)
    (hq₄ : q < 4) :
    IntegrableOn (fun x : V => ‖fderiv ℝ G x‖ ^ q) (ball 0 b) volume := by
  apply integrableOn_ball_of_norm_le_rpow (C := (2*ε)^q) (α := q) (by simp)
    (by simpa using hq₄)
  · filter_upwards [ae_restrict_mem (μ := (volume : Measure V)) measurableSet_ball,
      ae_restrict_of_ae ((volume : Measure V).ae_ne (0:V))] with x hx hx₀
    have hn := norm_pos_iff.mpr hx₀
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc
      _ ≤ (2*ε/‖x‖)^q := Real.rpow_le_rpow (norm_nonneg _)
        (L.norm_fderiv_le H ha hU hε hx₀ (mem_ball_zero_iff.mp hx)) hq.le
      _ = (2*ε)^q * ‖x‖^(-q) := by
        rw [Real.div_rpow (by positivity) hn.le,Real.rpow_neg hn.le,div_eq_mul_inv]
  · exact ((measurable_fderiv ℝ G).norm.pow_const q).aestronglyMeasurable

end DifferentialGeometry.FourManifold
