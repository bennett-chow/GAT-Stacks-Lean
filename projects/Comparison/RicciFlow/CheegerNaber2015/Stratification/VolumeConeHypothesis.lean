/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.VolumeEnergy

/-! The precise almost-volume-cone input needed for the original stratum-volume theorem. -/

noncomputable section

open Set Manifold Metric MeasureTheory
open scoped ENNReal NNReal ContDiff Manifold

universe u

namespace DifferentialGeometry

open Integral.Measure Geometry.Riemannian Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison

local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Centered almost-volume-cone rigidity with original Bishop–Gromov ratios at two radii.
A uniform small log drop around a small scale s gives a compact-link based chart on B_s(x).
The tolerance and the permitted outer and inner radii are quantified independently of M. -/
def HasVolumeConeRigidity (n : ℕ) (v : ℝ) : Prop :=
  ∀ ε > 0, ∃ L δ t₀ : ℝ, 1 ≤ L ∧ 0 < δ ∧ 0 < t₀ ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓡 n) ∞ M]
    [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 n) M) (_ : RiemannianMetricComplete g),
    RicciBoundedBelow g (-((n - 1 : ℕ) : ℝ)) →
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    ∀ p : M, v ≤ (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g p 1) →
    ∀ x ∈ riemannianBallOf g p 1, ∀ s : ℝ≥0, 0 < s → (s : ℝ) ≤ t₀ →
    logVolumeRatio g 1 x (L * s) - logVolumeRatio g 1 x ((s : ℝ) / L) ≤ δ →
    letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 n) M
    letI : PseudoMetricSpace M := g.toPseudoMetricSpace
    letI : MetricSpace M := .ofT0PseudoMetricSpace M
    HasBasedConeChart 0 ε s x

end DifferentialGeometry
