/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Measure.CommonIntrinsicNet
import DifferentialGeometry.Geometry.Metric.Convergence.Metric.QuadraticBounds

/-!
# Common intrinsic nets from literal compact C0 metric convergence

The existing covariant compact metric norm supplies a tail quadratic estimate.
Compact comparison bounds the unrestricted finite initial segment separately.
The resulting local bounds precede every source index and the terminal metric,
without compactness of the regular manifold or a new field topology.
-/

noncomputable section
open Set Filter Manifold MeasureTheory UniformSpace Bundle
open scoped Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure CheegerGromovCompactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The literal compact C0 metric norm controls the entire sequence on K,
including its unrestricted finite initial segment. -/
theorem exists_uniform_metric_quad_bound_of_compact_c0
    (g : ℕ → SmoothRiemannianMetric I M)
    (g₀ gRef : SmoothRiemannianMetric I M) {K : Set M} (hK : IsCompact K)
    (hg : MetricCPConvergenceOn K 0 g g₀ gRef) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n x, x ∈ K → ∀ v : TangentSpace I x,
      (g n).inner x v v ≤ C ^ 2 * g₀.inner x v v := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hg.eventually_quadratic_bounds hK (by norm_num : (0 : ℝ) < 1))
  choose C hC hbound using fun n : Fin N => equivOn_compact hK g₀ (g n)
  let B : ℝ := 2 + ∑ n : Fin N, C n
  have hsum : 0 ≤ ∑ n : Fin N, C n :=
    Finset.sum_nonneg (fun n _ => zero_le_one.trans (hC n))
  have hB : 2 ≤ B := by dsimp [B]; linarith
  have hBsq : B ≤ B ^ 2 := by nlinarith
  refine ⟨B, by linarith, ?_⟩
  intro n x hx v
  have hpos := metric_inner_self_nonneg g₀ x v
  by_cases hn : N ≤ n
  · have hb := (hN n hn x hx v).2
    calc
      (g n).inner x v v ≤ 2 * g₀.inner x v v := by simpa only [one_add_one_eq_two] using hb
      _ ≤ B ^ 2 * g₀.inner x v v := mul_le_mul_of_nonneg_right (hB.trans hBsq) hpos
  · let j : Fin N := ⟨n, Nat.lt_of_not_ge hn⟩
    have hCB : C j ≤ B := by
      have hle : C j ≤ ∑ k : Fin N, C k :=
        Finset.single_le_sum (fun k _ => zero_le_one.trans (hC k)) (Finset.mem_univ j)
      dsimp [B]
      linarith
    exact (hbound j x hx v).2.trans
      (mul_le_mul_of_nonneg_right (hCB.trans hBsq) hpos)

/-- Compact C0 convergence gives a common local quadratic bound for the actual
terminal metric and every source metric on the original regular manifold. -/
theorem exists_local_uniform_metric_quad_bound_of_compact_c0
    (g : Option ℕ → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (hg : ∀ K : Set M, IsCompact K → MetricCPConvergenceOn K 0
      (fun n => g (some n)) (g none) gRef) (x : M) :
    ∃ U ∈ 𝓝 x, ∃ C : ℝ, 0 < C ∧ ∀ i y, y ∈ U → ∀ v : TangentSpace I y,
      (g i).inner y v v ≤ C ^ 2 * (g none).inner y v v := by
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨K, hK, hKx⟩ := exists_compact_mem_nhds x
  obtain ⟨C, hC, hb⟩ := exists_uniform_metric_quad_bound_of_compact_c0
    (fun n => g (some n)) (g none) gRef hK (hg K hK)
  refine ⟨K, hKx, C, zero_lt_one.trans_le hC, ?_⟩
  intro i y hy v
  cases i with
  | none =>
    have hCsq : 1 ≤ C ^ 2 := by nlinarith
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hCsq (metric_inner_self_nonneg (g none) y v)
  | some n => exact hb n y hy v

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Literal native compact C0 convergence, physical domination and noncollapse
produce one finite original net for every source and terminal completion. -/
theorem exists_common_finite_intrinsic_net_of_compact_c0
    [SigmaCompactSpace M] [PreconnectedSpace M]
    (g : Option ℕ → SmoothRiemannianMetric I M) (gRef : SmoothRiemannianMetric I M)
    (hg : ∀ K : Set M, IsCompact K → MetricCPConvergenceOn K 0
      (fun n => g (some n)) (g none) gRef)
    (Ω : MeasureTheory.Measure M) [IsFiniteMeasure Ω]
    {r b : ℝ} (hr : 0 < r) (hb : 0 < b)
    (hdom : ∀ i, riemannianVolumeMeasure I M (g i) ≤ Ω)
    (hlower : ∀ i (x : M), ENNReal.ofReal b ≤
      riemannianVolumeMeasure I M (g i)
        {y | riemannianEDistOf (g i) x y < ENNReal.ofReal (r / 4)}) :
    let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
    ∃ A : Finset M, ∀ i,
      let : PseudoMetricSpace M := (g i).toPseudoMetricSpace
      ∀ z : Completion M, ∃ x ∈ A, dist z (x : Completion M) < r :=
  exists_common_finite_intrinsic_completion_net g (g none) Ω
    (exists_local_uniform_metric_quad_bound_of_compact_c0 g gRef hg) hr hb hdom hlower

end DifferentialGeometry.Geometry.Measure
