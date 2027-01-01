/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Curvature.RicciDecay
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.RicciLimit.NonnegativeMeasure

/-! A measured consequence of actual Ricci norm decay on prescribed proper limits.
The stronger exhaustion theorem retains the source maps and every radius. -/

noncomputable section
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry BonnetMyers _root_.Metric
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff ENNReal _root_.Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

/-- A prescribed proper actual Riemannian limit under dimension-weighted Ricci
norm decay carries a normalized full-support measure with sharp Euclidean comparison. -/
theorem exists_normalized_measure_of_ricci_norm_decay
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    (r : ℕ → ℝ) (hr : ∀ i, 0 ≤ r i) (hzero : Tendsto r atTop (𝓝 0))
    (hRic : ∀ i x, Real.sqrt (normSq0S (g i) x 2 (metricRicciAt (g i) x)) ≤
      ((Module.finrank ℝ E - 1 : ℕ) : ℝ) * r i ^ 2)
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (p : Y)
    (hlim :
      let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun i => Manifold.metrizableSpace I (M i)
      let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
      Metric.TendstoPointedGromovHausdorff M o p) :
    let : MeasurableSpace Y := borel Y
    let : BorelSpace Y := ⟨rfl⟩
    ∃ ν : Measure Y, IsLocallyFiniteMeasure ν ∧ ν.support = univ ∧ ν (ball p 1) = 1 ∧
      (∀ z : Y, ∀ s : ℝ, 0 < s → ν (sphere z s) = 0) ∧
      (∀ z : Y, ∀ a b : ℝ, 0 < a → a ≤ b →
        ν (closedBall z b) ≤
          ENNReal.ofReal ((b / a) ^ Module.finrank ℝ E) * ν (closedBall z a)) := by
  let : MeasurableSpace Y := borel Y
  let : BorelSpace Y := ⟨rfl⟩
  obtain ⟨⟨q, hq, hglobal⟩, hsmall⟩ := ricci_lower_bounds_of_norm_decay M g r hr hzero hRic
  have hR (m : ℕ) : (1 : ℝ) < m + 2 := by
    have := Nat.cast_nonneg (α := ℝ) m
    linarith
  have hmono : StrictMono (fun m : ℕ => (m : ℝ) + 2) := by
    intro a b hab
    have : (a : ℝ) < b := by exact_mod_cast hab
    dsimp only
    linarith
  have hRtop : Tendsto (fun m : ℕ => (m : ℝ) + 2) atTop atTop := by
    apply tendsto_atTop_mono (f := fun n : ℕ => (n : ℝ))
    · intro n; linarith
    · exact tendsto_natCast_atTop_atTop
  obtain ⟨_, _, ν, _, _, _, _, hloc, hsupp, hunit,
    _, _, _, _, _, _, _, _, _, _, _, _, hsphere, _, hcomp⟩ :=
    exists_normalized_riemannian_exhaustion_on_limit_of_asymptotic_nonnegative_ricci
      M g hg o hq (fun m => (m : ℝ) + 2) hR hmono hRtop hglobal hsmall p hlim
  exact ⟨ν, hloc, hsupp, hunit, hsphere, hcomp⟩
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
