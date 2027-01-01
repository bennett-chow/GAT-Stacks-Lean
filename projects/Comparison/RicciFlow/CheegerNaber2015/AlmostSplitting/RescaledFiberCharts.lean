/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.AlmostSplitting.HarmonicChartFiber
import RicciFlow.CheegerNaber2015.AlmostSplitting.GoodFiberCoordinates
import RicciFlow.CheegerNaber2015.CodimensionTwo.RadiusOnFiber

/-! # Uniform metric charts at the actual shrinking fiber minima in Section 5.2 -/

noncomputable section

open Manifold Set Metric Matrix Filter
open scoped Manifold ContDiff ENNReal NNReal Topology

namespace DifferentialGeometry

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Arbitrary fixed changes of target preserve continuity of a normalized
fiber tuple on a ball where one invertible correction is a splitting. -/
theorem continuousOn_normalizedFiberTuple_of_corrected_splitting {n k : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric (𝓡 n) M}
    (u : Fin k → M → ℝ) (s : Euc k) (t : ℝ) (A B : Matrix (Fin k) (Fin k) ℝ)
    (hB : IsUnit B) {x : M} {R ε : ℝ}
    (hs : IsComponentSplittingOnBall g (normalizedFiberTuple u s t B) x R ε) :
    ContinuousOn (euclideanTuple (normalizedFiberTuple u s t A)) (riemannianBallOf g x R) := by
  let D := A * B⁻¹
  have hmul : D * B = A := by
    dsimp [D]
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hB),
      Matrix.mul_one]
  have heq (j : Fin k) (y : M) : normalizedFiberTuple u s t A j y =
      ∑ l, D j l * normalizedFiberTuple u s t B l y := by
    let q := fun l => t⁻¹ * (u l y - s l)
    change A.mulVec q j = D.mulVec (B.mulVec q) j
    rw [Matrix.mulVec_mulVec, hmul]
  apply (PiLp.continuous_toLp 2 _).comp_continuousOn
  apply continuousOn_pi.mpr
  intro j
  simp_rw [heq]
  exact continuousOn_finsetSum _ (fun l _ => continuousOn_const.mul (hs.smooth l).continuousOn)

variable {n k : ℕ} (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))

/-- Every single chosen sequence of normalizations is eventually continuous
on each fixed rescaled ball, directly from the original good-value property. -/
theorem eventually_continuousOn_normalized_good_fibers
    (p x : ∀ i, M i) (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k) (G : ℕ → Set (Euc k))
    (A : ℕ → Matrix (Fin k) (Fin k) ℝ) {ε t : ℕ → ℝ} (ht : ∀ i, 0 < t i)
    (ht0 : Tendsto t atTop (𝓝 0)) (hG : ∀ i, IsSlicingGoodValueSet (g i) (p i) (u i) (ε i) (G i))
    (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) 1) (hs : ∀ i, s i ∈ G i)
    (hxs : ∀ i, euclideanTuple (u i) (x i) = s i) (K : ℝ) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    ∀ᶠ i in atTop, ContinuousOn (euclideanTuple (normalizedFiberTuple (u i) (s i) (t i) (A i)))
      (ball (x i) K) := by
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let R := max 1 K
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  filter_upwards [ht0.eventually_lt_const (one_div_pos.mpr hR)] with i hi
  obtain ⟨B, hB, _, _, hsplit, _⟩ := (hG i).exists_rescaled_splitting_on_fiber
    (hx i) (hs i) (hxs i) (ht i) hR ((le_div_iff₀ hR).mp hi.le)
  apply (continuousOn_normalizedFiberTuple_of_corrected_splitting (u i) (s i) (t i)
    (A i) B hB hsplit).mono
  intro y hy
  change edist (x i) y < ENNReal.ofReal R
  rw [edist_comm, edist_lt_ofReal]
  exact (mem_ball.mp hy).trans_le (le_max_right ..)

/-- The genuine fiber minimizer produces uniform metric charts at every
exact zero in each fixed rescaled observation ball, under the printed
coefficient convention in dimensions below 1000. -/
theorem eventually_metric_charts_at_rescaled_fiber_minima (hn : n < 1000)
    (p x : ∀ i, M i) (u : ∀ i, Fin k → M i → ℝ) (s : ℕ → Euc k)
    (A : ℕ → Matrix (Fin k) (Fin k) ℝ) (hA : ∀ i, IsUnit (A i))
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ < 1) (hx : ∀ i, x i ∈ riemannianBallOf (g i) (p i) ρ)
    {t : ℕ → ℝ} (ht : ∀ i, 0 < t i) (ht0 : Tendsto t atTop (𝓝 0))
    (hxscale : ∀ i, harmonicRadius (g i) (x i) = ENNReal.ofReal (t i))
    (hmin : ∀ i, IsMinOn (harmonicRadius (g i))
      (riemannianBallOf (g i) (p i) 1 ∩ (euclideanTuple (u i)) ⁻¹' {s i}) (x i)) (K : ℝ) :
    let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
    let m := Real.sqrt (1 - (n : ℝ) / 1000)
    let L := Real.sqrt (1 + (n : ℝ) / 1000)
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
    ∀ᶠ i in atTop, ∀ y ∈ ball (x i) K,
      euclideanTuple (normalizedFiberTuple (u i) (s i) (t i) (A i)) y = 0 →
      Metric.AdmitsEuclideanMetricChart n y ((1 / 2) / 2) (1 / 2) ((1 / 2) / 2 * m)
        (Real.toNNReal (max L (4 / m))) := by
  let g' := fun i => scaleMetric ((t i)⁻¹ ^ 2) (sq_pos_of_pos (inv_pos.mpr (ht i))) (g i)
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g' i).toPseudoMetricSpace
  let R := max 1 K
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left ..)
  filter_upwards [ht0.eventually_lt_const (div_pos (sub_pos.mpr hρ1) hR)] with i hi
  intro y hy h0
  have hroom : ρ + t i * R ≤ 1 := by linarith [(lt_div_iff₀ hR).mp hi]
  have hyR : y ∈ riemannianBallOf (g' i) (x i) R := by
    change edist (x i) y < ENNReal.ofReal R
    rw [edist_comm, edist_lt_ofReal]
    exact (mem_ball.mp hy).trans_le (le_max_right ..)
  have hz (j : Fin k) : normalizedFiberTuple (u i) (s i) (t i) (A i) j y = 0 :=
    congrArg (fun z : Euc k => z j) h0
  have hrad := (harmonicRadius_bounds_on_rescaled_fiber (g i) (u i) (p i) (x i) (s i)
    (ht i) hρ hR (hx i) (hxscale i) (hmin i) hroom (hA i)).2 y hyR hz
  exact HarmonicRadius.admitsEuclideanMetricChart_of_lt_harmonicRadius hn (by norm_num)
    (lt_of_lt_of_le (by norm_num : ENNReal.ofReal (1 / 2) < 1) hrad)

end DifferentialGeometry
