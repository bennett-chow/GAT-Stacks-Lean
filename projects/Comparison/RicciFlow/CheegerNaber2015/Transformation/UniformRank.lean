/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Transformation.RankInduction

/-!
# The uniform transformation theorem at fixed rank

The sequential conclusion of the rank induction excludes counterexamples for
a null sequence of positive splitting tolerances. This yields a single tolerance
before the choice of manifold, splitting map, center and radius.
-/

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal ProbabilityTheory Matrix

namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- The transformation theorem with componentwise gradient splitting, for each target
rank in dimension at least two. A single positive tolerance works for every complete
connected manifold with the stated local Ricci lower bound and for every admissible
positive radius above the positive-degree singular scale of the original map. -/
theorem exists_pos_componentSplitting_transformation_of_rank
    (hn : 2 ≤ Module.finrank ℝ E) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
      [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g) (p : M),
      ricciBoundedBelowOn g (riemannianBallOf g p 3) (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) →
      ∀ (u : Fin k → M → ℝ) (hu : IsComponentSplittingOnBall g u p 2 δ)
        (x : M) (hx : x ∈ riemannianBallOf g p 1) (r : ℝ),
        0 < r → r ≤ 1 / 2 → hu.singularScale hg hx ≤ r →
        ∃ A : Matrix (Fin k) (Fin k) ℝ, A.IsLowerTriangular ∧ (∀ a, 0 < A a a) ∧
          IsComponentSplittingOnBall g (fun a y => ∑ b, A a b * u b y) x r ε := by
  classical
  by_contra hnot
  push Not at hnot
  let d := fun i : ℕ => min ε (1 / ((i : ℝ) + 1))
  have hd (i : ℕ) : 0 < d i := by dsimp [d]; positivity
  have hdε (i : ℕ) : d i ≤ ε := min_le_left _ _
  have hd1 (i : ℕ) : d i ≤ 1 := by
    apply (min_le_right _ _).trans
    exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) i])
  have hdzero : Tendsto d atTop (𝓝 0) := by
    simpa only [min_eq_right hε.le] using
      (tendsto_const_nhds (x := ε)).min tendsto_one_div_add_atTop_nhds_zero_nat
  choose M topo chart manifold t2 tangent_t2 compact connected g hg p hRic u hu x hx r
    hr hhalf hs hbad using fun i => hnot (d i) (hd i) (hdε i) (hd1 i)
  let : ∀ i, TopologicalSpace (M i) := topo
  let : ∀ i, ChartedSpace H (M i) := chart
  let : ∀ i, IsManifold I ∞ (M i) := manifold
  let : ∀ i, T2Space (M i) := t2
  let : ∀ i, T2Space (TangentBundle I (M i)) := tangent_t2
  let : ∀ i, SigmaCompactSpace (M i) := compact
  let : ∀ i, ConnectedSpace (M i) := connected
  have h := eventually_componentSplitting_transformations_of_rank hn k M g hg p hRic
    u d hdzero hu x hx ε hε
  obtain ⟨i, hi⟩ := h.exists
  obtain ⟨A, hA, hpos, hsplit⟩ := hi (r i) (hr i) (hhalf i) (hs i)
  exact hbad i A hA hpos hsplit

end DifferentialGeometry
