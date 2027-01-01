/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.Rigidity
import RicciFlow.CheegerNaber2015.Stratification.RicciTubeReduction

/-! The quantitative stratification volume theorem from the original geometric hypotheses. -/

noncomputable section

open Set MeasureTheory Metric Manifold
open scoped NNReal ENNReal ContDiff Manifold

universe u

namespace DifferentialGeometry

open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Theorem 7.4 for n ≥ 2. The volume and distance are those of the original metric.
For each stratum rank the same constant works for every allowed manifold and every
observation scale. -/
theorem exists_quantitative_stratum_tube_bound_of_two_le
    {n : ℕ} (hn : 2 ≤ n) (k : ℕ) {v ε η : ℝ} (hv : 0 < v) (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
      [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
      (g : SmoothRiemannianMetric (𝓡 n) M) (hg : RiemannianMetricComplete g),
      RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
      letI : MeasurableSpace M := borel M
      letI : BorelSpace M := ⟨rfl⟩
      ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
      letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
      letI : PseudoMetricSpace M := g.toPseudoMetricSpace
      letI : MetricSpace M := .ofT0PseudoMetricSpace M
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using (show n ≠ 0 by omega)⟩
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      HasQuantitativeStratumTubeBound (riemannianVolumeMeasure (𝓡 n) M g)
        (riemannianBallOf g p 1) n k ε η C :=
  exists_quantitative_stratum_tube_bound_of_volume_cone (by omega) k hv hε hη
    (hasVolumeConeRigidity_of_two_le hn v)

end DifferentialGeometry
