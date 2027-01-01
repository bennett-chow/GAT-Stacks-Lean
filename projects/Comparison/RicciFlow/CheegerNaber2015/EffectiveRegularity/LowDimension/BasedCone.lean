/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.FixedModels
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.FixedModels

/-! Rank-zero based cone tests in dimensions two and three. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- In dimensions two and three even the based rank-zero cone test forces an accurate
Euclidean two-ball, uniformly under bounded Ricci curvature and noncollapse. -/
theorem exists_euclidean_closedBall_tolerance_of_low_dimensional_based_cone
    {n : ℕ} (hn : 2 ≤ n) (hn₃ : n ≤ 3) {v ε : ℝ} (hv : 0 < v) (hε : 0 < ε) :
    ∃ δ > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ (n - 1 : ℕ)) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p 1) →
      HasBasedConeChart 0 δ 2 p → ghDistClosedBalls p (0 : Euc n) 2 < ε := by
  classical
  by_contra! H
  let c (i : ℕ) := (i : ℝ) + 1
  have hc1 (i : ℕ) : 1 ≤ c i := by dsimp [c]; linarith [Nat.cast_nonneg (α := ℝ) i]
  have hc (i : ℕ) : 0 < c i := zero_lt_one.trans_le (hc1 i)
  have hct : Tendsto c atTop atTop :=
    tendsto_atTop_mono (fun i => by dsimp [c]; linarith) tendsto_natCast_atTop_atTop
  let s (i : ℕ) := (c i)⁻¹ ^ 2
  have hs (i : ℕ) : 0 < s i := sq_pos_of_pos (inv_pos.mpr (hc i))
  choose M top ch sm sep sepT sig conn g hg p hRic hv' hsym hbad using fun i => H (s i) (hs i)
  let : ∀ i, TopologicalSpace (M i) := top
  let : ∀ i, ChartedSpace (Euc n) (M i) := ch
  let : ∀ i, IsManifold (𝓡 n) ∞ (M i) := sm
  let : ∀ i, T2Space (M i) := sep
  let : ∀ i, T2Space (TangentBundle (𝓡 n) (M i)) := sepT
  let : ∀ i, SigmaCompactSpace (M i) := sig
  let : ∀ i, ConnectedSpace (M i) := conn
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  choose Z dZ cZ F hF using hsym
  let e (i : ℕ) := s i * 2
  have he (i : ℕ) : 0 ≤ e i := mul_nonneg (hs i).le (by norm_num)
  have he0 : Tendsto (fun i => c i * e i) atTop (𝓝 0) := by
    convert hct.inv_tendsto_atTop.mul_const 2 using 1
    · funext i; change c i * ((c i)⁻¹ ^ 2 * 2) = (c i)⁻¹ * 2; field_simp
    · norm_num
  have Hs : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun i => ghDistClosedBalls (p (φ i)) (0 : Euc n) 2) atTop (𝓝 0) := by
    by_cases h : 3 ≤ n
    · exact exists_euclidean_closedBall_subsequence_of_codimension_three_models
        h (by omega : n - 3 ≤ 0) M g hg p hRic hv Z hc1 hct he he0
        (Eventually.of_forall hv') (fun i => ⟨F i, hF i⟩)
    · exact exists_euclidean_closedBall_subsequence_of_split_models
        hn (by omega : n - 2 ≤ 0) M g hg p hRic hv Z hc1 hct he he0
        (Eventually.of_forall hv') (fun i => ⟨F i, hF i⟩)
  obtain ⟨φ, _, hφ⟩ := Hs
  obtain ⟨i, hi⟩ := (hφ.eventually_lt_const hε).exists
  exact (hbad (φ i)).not_gt hi

end DifferentialGeometry
