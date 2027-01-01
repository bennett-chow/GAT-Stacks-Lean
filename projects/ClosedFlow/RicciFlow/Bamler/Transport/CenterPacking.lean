/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Transport.CenterSeparation
import DifferentialGeometry.Geometry.Metric.Distance.Ball

/-!
# Disjoint spatial center balls from transport packings

A dimensional time window makes the actual center root budgets small
relative to the packing radius. Overlap of two source-slice center balls
would put one original pole in both transport balls. This argument uses
super-Ricci contraction for the same kernel and the actual metric at the
common time; it does not presume symmetry of transport-ball membership.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Transport

/-- Dimensional time window used to turn transport packings into spatial
packings of actual center balls. -/
def centerPackingTimeScale (n : ℕ) : ℝ :=
  min (1 / 4) (1 / (64 * Hn n))

theorem centerPackingTimeScale_pos (n : ℕ) :
    0 < centerPackingTimeScale n := by
  unfold centerPackingTimeScale
  exact lt_min (by norm_num)
    (div_pos (by norm_num) (mul_pos (by norm_num) (Hn_pos n)))

theorem centerPackingTimeScale_le_quarter (n : ℕ) :
    centerPackingTimeScale n ≤ 1 / 4 :=
  min_le_left _ _

theorem mul_centerPackingTimeScale_le_one (n : ℕ) :
    64 * Hn n * centerPackingTimeScale n ≤ 1 := by
  have hp : 0 < 64 * Hn n := mul_pos (by norm_num) (Hn_pos n)
  have h := (le_div_iff₀ hp).mp (min_le_right (1 / 4 : ℝ) (1 / (64 * Hn n)))
  change centerPackingTimeScale n * (64 * Hn n) ≤ 1 at h
  nlinarith

private theorem center_root_budget_le_quarter (n : ℕ) {ℓ d : ℝ}
    (hℓ : 0 < ℓ) (hd : d ≤ 2 * centerPackingTimeScale n * ℓ ^ 2) :
    Real.sqrt (Hn n * d) ≤ ℓ / 4 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  have h₁ := mul_le_mul_of_nonneg_left hd (Hn_pos n).le
  have h₂ := mul_le_mul_of_nonneg_right
    (mul_centerPackingTimeScale_le_one n) (sq_nonneg ℓ)
  nlinarith [sq_nonneg ℓ]

private theorem center_time_budget_le_sq (n : ℕ) (ℓ : ℝ) :
    2 * centerPackingTimeScale n * ℓ ^ 2 ≤ ℓ ^ 2 := by
  have h := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (centerPackingTimeScale_le_quarter n)
      (by norm_num : (0 : ℝ) ≤ 2)) (sq_nonneg ℓ)
  nlinarith [sq_nonneg ℓ]

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Disjoint transport balls have disjoint actual spatial center balls
during the short dimensional window before both poles. The common time is
admitted by the past-face and gap hypotheses; no lower positive gap is
required, so either center may be at its Dirac endpoint. -/
theorem disjoint_center_balls_of_disjoint_transportBalls
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b u ℓ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K)
    (hg : MetricFamilyLocallySmoothOn g a b)
    (hSR : ∀ t ∈ Ioo a b, ∀ (x : M) (v : TangentSpace I x),
      -2 * ricciTensor (g t) x v v ≤ deriv (fun r => (g r).inner x v v) t)
    (p q : SlabPoint M a b) (hℓ : 0 < ℓ)
    (hpast : a ≤ p.2.1 - ℓ ^ 2) (hqpast : a ≤ q.2.1 - ℓ ^ 2)
    (hpgap : p.2.1 - u ≤ 2 * centerPackingTimeScale (Module.finrank ℝ E) * ℓ ^ 2)
    (hqgap : q.2.1 - u ≤ 2 * centerPackingTimeScale (Module.finrank ℝ E) * ℓ ^ 2)
    {z w : M} (hz : IsHnCenter g K p.1 p.2.1 u z)
    (hw : IsHnCenter g K q.1 q.2.1 u w)
    (hdis : Disjoint (transportBall g K hK p ℓ) (transportBall g K hK q ℓ)) :
    Disjoint (riemannianBallOf (g u) z (ℓ / 4))
      (riemannianBallOf (g u) w (ℓ / 4)) := by
  have hptime : p.2.1 - u ≤ ℓ ^ 2 :=
    hpgap.trans (center_time_budget_le_sq _ ℓ)
  have hqtime : q.2.1 - u ≤ ℓ ^ 2 :=
    hqgap.trans (center_time_budget_le_sq _ ℓ)
  have hqu : q.2.1 - ℓ ^ 2 ≤ u := by linarith
  have hau : a ≤ u := hqpast.trans hqu
  apply Set.disjoint_left.mpr
  intro y hyz hyw
  let : PseudoMetricSpace M := (g u).toPseudoMetricSpace
  have hzy : dist z y < ℓ / 4 := by
    change edist z y < ENNReal.ofReal (ℓ / 4) at hyz
    exact edist_lt_ofReal.mp hyz
  have hwy : dist w y < ℓ / 4 := by
    change edist w y < ENNReal.ofReal (ℓ / 4) at hyw
    exact edist_lt_ofReal.mp hyw
  have hzw : (riemannianEDistOf (g u) z w).toReal < ℓ / 2 := by
    change dist z w < ℓ / 2
    have ht := dist_triangle z y w
    rw [dist_comm y w] at ht
    linarith
  have hpbudget := center_root_budget_le_quarter (Module.finrank ℝ E) hℓ hpgap
  have hqbudget := center_root_budget_le_quarter (Module.finrank ℝ E) hℓ hqgap
  have hcenter := distanceAt_le_center_dist_add hK p q hau hz.1 hw.1 hz hw
  have hdu : distanceAt g K hK p q hau hz.1 hw.1 < ℓ := by
    linarith
  have hcontract := distanceAt_mono g K hK hg hSR q p hqpast hqu hw.1 hz.1
  have hpq : p ∈ transportBall g K hK q ℓ := by
    refine ⟨hqpast, by nlinarith [sq_nonneg ℓ], hqu.trans hz.1, ?_, ?_⟩
    · linarith [hw.1]
    · apply hcontract.trans_lt
      rw [distanceAt_comm]
      exact hdu
  exact Set.disjoint_left.mp hdis (mem_transportBall_self g K hK p hℓ hpast) hpq

end RicciFlow.Bamler.Transport
