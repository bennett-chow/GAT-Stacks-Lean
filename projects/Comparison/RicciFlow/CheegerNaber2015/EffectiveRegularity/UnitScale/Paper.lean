/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.UnitInterval
import RicciFlow.CheegerNaber2015.EffectiveRegularity.UnitScale.CodimensionThree
import RicciFlow.CheegerNaber2015.EffectiveRegularity.UnitScale.SplitCone
import RicciFlow.CheegerNaber2015.EffectiveRegularity.UnmarkedCone.UnitScale

/-! Unit harmonic and Einstein regularity scales at the original marked point. -/
noncomputable section
open Set Manifold Metric MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Curvature Geometry.Riemannian Integral.Measure Tensor0SBundle HarmonicRadius
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- At splitting rank `k`, one tolerance in the original unmarked two-ball test controls
both the printed harmonic radius and the pointwise Einstein curvature on the unit ball. -/
def UnitScaleConeCriterion (n k : ℕ) (hn : 0 < n) (v : ℝ) : Prop :=
  ∃ ε > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ ε) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z],
        ghDistClosedBalls p (SplitCone.vertex : SplitCone k Z) 2 < ε →
        HasEllipticChart g (1 / 2) 2 p 1 ∧ 1 ≤ harmonicRadius g p ∧
          ∀ c : ℝ, HasEinsteinConstantOn g univ c → regularityScale g p = 1 ∧
            ∀ y ∈ riemannianBallOf g p 1, riemannCurvatureNorm g y ≤ 1

private theorem criterion_of_positive_rank {n k : ℕ} (hn : 0 < n) {v : ℝ}
    (H : ∃ ε > 0, ∀ (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
      [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)]
      [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 n) M)
      (hg : RiemannianMetricComplete g) (p : M),
      (∀ z, Real.sqrt (normSq0S g z 2 (metricRicciAt g z)) ≤ ε) →
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
      letI := Manifold.metrizableSpace (𝓡 n) M
      letI := g.toPseudoMetricSpace
      letI := MetricSpace.ofT0PseudoMetricSpace M
      letI := hg.properSpace_toPseudoMetricSpace
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) M g (riemannianBallOf g p 1) →
      ∀ (Z : Type) [MetricSpace Z] [CompactSpace Z],
        ghDistClosedBalls p (SplitCone.vertex : SplitCone k Z) 2 < ε →
        HasEllipticChart g (1 / 2) 2 p 1 ∧ 1 ≤ harmonicRadius g p ∧
          ∀ c : ℝ, HasEinsteinConstantOn g univ c → regularityScale g p = 1) :
    UnitScaleConeCriterion n k hn v := by
  obtain ⟨ε, hε, H⟩ := H
  refine ⟨ε, hε, ?_⟩
  intro M _ _ _ _ _ _ _ g hg p hRic
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
  let := Manifold.metrizableSpace (𝓡 n) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  let := hg.properSpace_toPseudoMetricSpace
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hvol Z _ _ hB
  obtain ⟨hc, hr, hE⟩ := H M g hg p hRic ((ENNReal.ofReal_le_ofReal hvol).trans
    ENNReal.ofReal_toReal_le) Z hB
  refine ⟨hc,hr,fun c he => ⟨hE c he, ?_⟩⟩
  simpa using ((le_regularityScale_iff g p zero_lt_one).mp (hE c he).ge).2

/-- Theorem 2.11, for every positive dimension at the printed splitting rank. -/
theorem epsilon_regularity_of_codimension_one_ball {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 < v) :
    UnitScaleConeCriterion n (n-1) hn v := by
  by_cases h : n = 1
  · subst n
    obtain ⟨ε,hε,H⟩ := exists_one_dimensional_unit_chart_of_cone.{0} hv
    refine ⟨ε, hε, ?_⟩
    intro M _ _ _ _ _ _ _ g hg p _
    let : NeZero (Module.finrank ℝ (Euc 1)) := ⟨by simp⟩
    let := Manifold.metrizableSpace (𝓡 1) M
    let := g.toPseudoMetricSpace
    let := MetricSpace.ofT0PseudoMetricSpace M
    let := hg.properSpace_toPseudoMetricSpace
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    intro hvol Z _ _ hB
    obtain ⟨hc,hr,hk⟩ := H M g hg p hvol Z hB
    refine ⟨hc,hr,fun _ _ => ⟨hk, ?_⟩⟩
    simpa using ((le_regularityScale_iff g p zero_lt_one).mp hk.ge).2
  have h₂ : 2 ≤ n := by omega
  rw [show n-1 = n-2+1 by omega]
  apply criterion_of_positive_rank hn
  exact
    exists_unit_harmonic_and_einstein_scales_of_split_cone.{0} (k := n-2) h₂ (by omega) hv

/-- Theorem 6.1, including the unmarked rank-zero case in dimension three. -/
theorem epsilon_regularity_of_codimension_three_ball {n : ℕ} (hn : 3 ≤ n) {v : ℝ} (hv : 0 < v) :
    UnitScaleConeCriterion n (n-3) (by omega) v := by
  by_cases h₃ : n = 3
  · subst n
    obtain ⟨ε,hε,H⟩ := exists_low_dimensional_unit_chart_of_unmarked_cone
      (by decide : 2 ≤ 3) le_rfl hv
    refine ⟨ε, hε, ?_⟩
    intro M _ _ _ _ _ _ _ g hg p hRic
    let : NeZero (Module.finrank ℝ (Euc 3)) := ⟨by simp⟩
    let := Manifold.metrizableSpace (𝓡 3) M
    let := g.toPseudoMetricSpace
    let := MetricSpace.ofT0PseudoMetricSpace M
    let := hg.properSpace_toPseudoMetricSpace
    let : MeasurableSpace M := borel M
    let : BorelSpace M := ⟨rfl⟩
    intro hvol Z _ _ hB
    obtain ⟨hc,hr,hk⟩ := H M g hg p hRic ((ENNReal.ofReal_le_ofReal hvol).trans
      ENNReal.ofReal_toReal_le) Z hB
    refine ⟨hc,hr,fun _ _ => ⟨hk, ?_⟩⟩
    simpa using ((le_regularityScale_iff g p zero_lt_one).mp hk.ge).2
  rw [show n-3 = n-4+1 by omega]
  apply criterion_of_positive_rank (by omega)
  exact
    exists_unit_harmonic_and_einstein_scales_of_codimension_three_ball (k := n-4) hn (by omega) hv

end DifferentialGeometry
