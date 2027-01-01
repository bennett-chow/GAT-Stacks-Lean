/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.UniformTubeConstant
import RicciFlow.CheegerNaber2015.Stratification.DimensionOne.Rigidity
import RicciFlow.CheegerNaber2015.Stratification.VolumeCone.Rigidity

/-! Cheeger–Naber, Theorem 7.4, with the original stratum, volume, ranks and radii. -/

noncomputable section

open Set MeasureTheory Metric Manifold
open scoped NNReal ENNReal ContDiff Manifold

universe u

namespace DifferentialGeometry

open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Centered almost-volume-cone rigidity in every positive dimension under the
original one-ball lower-volume bound. -/
theorem hasVolumeConeRigidity_of_pos {n : ℕ} (hn : 0 < n) {v : ℝ} (hv : 0 < v) :
    HasVolumeConeRigidity.{u} n v := by
  by_cases h : 2 ≤ n
  · exact hasVolumeConeRigidity_of_two_le h _
  · obtain rfl : n = 1 := by omega
    exact hasVolumeConeRigidity_one hv

/-- Theorem 7.4, equation (7.5). One constant depending only on dimension, the
volume lower bound and the two positive tolerances controls all stratum ranks
and all radii up to one in all complete connected manifolds of positive dimension. -/
theorem exists_quantitative_stratum_tube_bound
    {n : ℕ} (hn : 0 < n) {v ε η : ℝ} (hv : 0 < v) (hε : 0 < ε) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ,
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
      letI : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simpa using hn.ne'⟩
      letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
      HasQuantitativeStratumTubeBound (riemannianVolumeMeasure (𝓡 n) M g)
        (riemannianBallOf g p 1) n k ε η C :=
  exists_rank_uniform_stratum_tube_bound_of_volume_cone hn hv hε hη
    (hasVolumeConeRigidity_of_pos hn hv)

end DifferentialGeometry
